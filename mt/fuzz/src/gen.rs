//! Random programs in the shapes that compilers emit and that the optimiser looks for.
use crate::engines::{sys_hash, Case, Mem, Region, HEAP, INPUT, RO0, STACK, TEXT};

pub struct Rng(pub u64);
impl Rng {
    pub fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E3779B97F4A7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58476D1CE4E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D049BB133111EB);
        z ^ (z >> 31)
    }
    pub fn n(&mut self, n: usize) -> usize { (self.next() >> 8) as usize % n.max(1) }
    pub fn p(&mut self, pct: usize) -> bool { self.n(100) < pct }
    pub fn of<T: Copy>(&mut self, s: &[T]) -> T { s[self.n(s.len())] }
}

#[derive(Clone, Copy, Debug)]
struct I { op: u8, d: u8, s: u8, o: i16, k: i32, lbl: Option<usize>, call: Option<usize> }

/// What a register is known to hold: an address (offset in and size of its region) or a number.
#[derive(Clone, Copy, Debug)]
enum K { P { rg: usize, off: i64 }, S, Small(i64) }

pub struct G { r: Rng, v: u8, code: Vec<I>, lbl: Vec<Option<usize>>, k: [K; 11], sizes: Vec<i64>, fns: Vec<usize>, tails: Vec<usize>, in_fn: bool, depth: usize, spill: Vec<(i16, K)>, hot: Vec<u8> }

const W: [usize; 4] = [1, 2, 4, 8];

impl G {
    fn e(&mut self, op: u8, d: u8, s: u8, o: i16, k: i32) { self.code.push(I { op, d, s, o, k, lbl: None, call: None }) }
    fn j(&mut self, op: u8, d: u8, s: u8, k: i32, l: usize) { self.code.push(I { op, d, s, o: 0, k, lbl: Some(l), call: None }) }
    fn label(&mut self) -> usize { self.lbl.push(None); self.lbl.len() - 1 }
    fn bind(&mut self, l: usize) { self.lbl[l] = Some(self.code.len()) }
    fn lddw(&mut self, d: u8, v: u64) {
        if self.v == 2 { self.e(0xb4, d, 0, 0, v as i32); self.e(0xf7, d, 0, 0, (v >> 32) as i32); }
        else { self.e(0x18, d, 0, 0, v as i32); self.e(0, 0, 0, 0, (v >> 32) as i32); }
        self.k[d as usize] = K::S;
    }
    fn wr(&self, w: usize) -> usize { W.iter().position(|&x| x == w).unwrap() }
    fn ld(&mut self, w: usize, d: u8, b: u8, o: i16) {
        let i = self.wr(w);
        let op = if self.v == 2 { [0x2c, 0x3c, 0x8c, 0x9c][i] } else { [0x71, 0x69, 0x61, 0x79][i] };
        self.e(op, d, b, o, 0);
        if d != 10 { self.k[d as usize] = K::S; }
    }
    fn st(&mut self, w: usize, b: u8, s: u8, o: i16) {
        let i = self.wr(w);
        let op = if self.v == 2 { [0x2f, 0x3f, 0x8f, 0x9f][i] } else { [0x73, 0x6b, 0x63, 0x7b][i] };
        self.e(op, b, s, o, 0);
    }
    fn sti(&mut self, w: usize, b: u8, o: i16, k: i32) {
        let i = self.wr(w);
        let op = if self.v == 2 { [0x27, 0x37, 0x87, 0x97][i] } else { [0x72, 0x6a, 0x62, 0x7a][i] };
        self.e(op, b, 0, o, k);
    }
    fn imm(&mut self) -> i32 {
        match self.r.n(10) {
            0..=3 => self.r.n(9) as i32,
            4 => -(self.r.n(9) as i32),
            5 => self.r.of(&[16, 32, 64, 127, 128, 255, 256, 4096, 0xffff, 0x7fff_ffff]),
            6 => 1 << self.r.n(31),
            7 => self.r.of(&[i32::MIN, -1, -128, -129, -4096]),
            _ => self.r.next() as i32,
        }
    }
    fn any(&mut self) -> u8 { if !self.hot.is_empty() && self.r.p(60) { let h = self.hot.clone(); self.r.of(&h) } else { self.r.n(10) as u8 } }
    /// A register to overwrite. Addresses are kept most of the time.
    fn dst(&mut self) -> u8 {
        for _ in 0..6 {
            let d = self.any();
            if !matches!(self.k[d as usize], K::P { .. }) || self.r.p(4) { return d; }
        }
        0
    }
    fn ptr(&mut self) -> Option<(u8, usize, i64)> {
        let v: Vec<_> = (0..10u8).filter_map(|i| if let K::P { rg, off } = self.k[i as usize] { Some((i, rg, off)) } else { None }).collect();
        if v.is_empty() { None } else { Some(v[self.r.n(v.len())]) }
    }
    fn off_in(&mut self, rg: usize, off: i64, w: usize) -> i16 {
        let size = self.sizes[rg];
        if self.r.p(2) { return (size - off - self.r.n(2 * w + 2) as i64 + self.r.n(3) as i64).clamp(-32768, 32767) as i16; }
        let room = (size - w as i64).max(0) as usize;
        let at = match self.r.n(4) { 0 => self.r.n(room.min(40) + 1), 1 => (self.r.n(room / 8 + 1)) * 8, _ => self.r.n(room.min(160) / 8 + 1) * 8 + if self.r.p(15) { self.r.n(8) } else { 0 } };
        (at.min(room) as i64 - off).clamp(-32768, 32767) as i16
    }
    fn alu(&mut self, d: u8) {
        let x64 = self.r.p(70);
        let c: u8 = if x64 { 7 } else { 4 };
        let reg = self.r.p(50);
        let s = self.any();
        let pqr = self.v == 2;
        let mut ops = vec![0x00u8, 0x00, 0x00, 0x10, 0x40, 0x50, 0x50, 0x60, 0x70, 0xa0, 0xb0, 0xb0, 0xc0];
        if !pqr { ops.extend([0x20, 0x30, 0x90, 0x80]); }
        if self.r.p(4) && !pqr { let k = self.r.of(&[16, 32, 64]); self.e(0xd4, d, 0, 0, k); self.k[d as usize] = K::S; return; }
        if self.r.p(4) { let k = self.r.of(&[16, 32, 64]); self.e(0xdc, d, 0, 0, k); self.k[d as usize] = K::S; return; }
        if pqr && self.r.p(20) {
            let op = self.r.of(&[0x26u8, 0x36, 0x46, 0x56, 0x66, 0x76, 0x86, 0x96, 0xb6, 0xc6, 0xd6, 0xe6, 0xf6]);
            let op = if op == 0x26 { 0x36 } else { op };
            if reg { self.e(op | 8, d, s, 0, 0) } else { let k = self.imm(); self.e(op, d, 0, 0, if k == 0 { 3 } else { k }) }
            self.k[d as usize] = K::S;
            return;
        }
        let op = self.r.of(&ops);
        let sh = matches!(op, 0x60 | 0x70 | 0xc0);
        let copy = op == 0xb0 && x64 && reg;
        if op == 0x80 { self.e(c | op, d, 0, 0, 0) }
        else if reg { self.e(c | op | 8, d, s, 0, 0) }
        else {
            let mut k = self.imm();
            if sh { let m = if x64 { 64 } else { 32 }; k = if self.r.p(40) { self.r.of(&[1, 2, 3, 8, m / 2, m - 1, 0]) } else { self.r.n(m as usize) as i32 }; }
            if matches!(op, 0x30 | 0x90) && k == 0 { k = 7; }
            self.e(c | op, d, 0, 0, k)
        }
        self.k[d as usize] = if copy { self.k[s as usize] } else { K::S };
    }
    fn cond(&mut self) -> u8 {
        let op = self.r.of(&[0x10u8, 0x10, 0x20, 0x30, 0x40, 0x50, 0x50, 0x60, 0x70, 0xa0, 0xa0, 0xb0, 0xc0, 0xd0]);
        op | if self.v >= 3 && self.r.p(25) { 6 } else { 5 }
    }
    /// A jump on a random condition.
    fn br(&mut self, l: usize) {
        let op = self.cond();
        let d = self.any();
        if self.r.p(40) { let s = self.any(); self.j(op | 8, d, s, 0, l) } else { let k = self.imm(); self.j(op, d, 0, k, l) }
    }
    fn derive(&mut self) {
        let Some((b, rg, off)) = self.ptr() else { return };
        let d = self.any();
        if b != d && self.r.p(85) { self.e(0xbf, d, b, 0, 0); self.k[d as usize] = self.k[b as usize]; }
        let to = self.r.n((self.sizes[rg].min(200) + 1) as usize) as i64;
        let to = if self.r.p(70) { to & !7 } else { to };
        let k = (to - off) as i32;
        let t = if b != d && !matches!(self.k[d as usize], K::P { .. }) { b } else { d };
        if self.r.p(25) && self.v != 2 { self.e(0x17, t, 0, 0, k.wrapping_neg()) } else { self.e(0x07, t, 0, 0, k) }
        self.k[t as usize] = K::P { rg, off: to };
    }
    fn save(&self) -> [K; 11] { self.k }
    /// After two ways join, an address is known only if both agree.
    fn join(&mut self, a: [K; 11]) {
        for i in 0..11 {
            self.k[i] = match (self.k[i], a[i]) {
                (K::P { rg, off }, K::P { rg: r2, off: o2 }) if rg == r2 && off == o2 => K::P { rg, off },
                _ => K::S,
            };
        }
    }
    fn mem_op(&mut self) {
        let w = self.r.of(&[1usize, 1, 2, 4, 8, 8, 8]);
        if self.r.p(30) && self.v != 1 && self.v != 2 || self.ptr().is_none() {
            let slots = [-8i16, -16, -24, -32, -40, -48, -64, -128, -136, -200, -256, -264, -512, -4096];
            let mut o = self.r.of(&slots) + if self.r.p(10) { self.r.n(8) as i16 } else { 0 };
            if o as i32 + w as i32 > 0 { o = -(w as i16); }
            if self.r.p(1) { o = self.r.of(&[-4097i16, -4100, -7, 0, 8, -4104, 100]); }
            match self.r.n(5) { 0 | 1 => { let d = self.dst(); self.ld(w, d, 10, o) } 2 => { let k = self.imm(); self.sti(w, 10, o, k) } _ => { let s = self.any(); self.st(w, 10, s, o) } }
            return;
        }
        let (b, rg, off) = self.ptr().unwrap();
        let o = self.off_in(rg, off, w);
        let store = (rg != 0 || self.r.p(2)) && self.r.p(45);
        if store { if self.r.p(30) { let k = self.imm(); self.sti(w, b, o, k) } else { let s = self.any(); self.st(w, b, s, o) } }
        else { let d = if self.r.p(3) { b } else { self.dst() }; self.ld(w, d, b, o) }
    }
    fn stmt(&mut self) {
        let deep = self.depth >= 3;
        match self.r.n(if deep { 62 } else { 100 }) {
            0..=15 => { let d = self.dst(); self.alu(d) }
            16..=33 => { for _ in 0..1 + self.r.n(4) { self.mem_op() } }
            34..=37 => { // read, change, write back
                let Some((b, rg, off)) = self.ptr() else { return };
                let w = self.r.of(&W);
                let o = self.off_in(rg, off, w);
                let d = self.dst();
                if d == b { return; }
                self.ld(w, d, b, o);
                match self.r.n(3) { 0 => { let s = self.any(); self.e(0x0f, d, s, 0, 0) } 1 => { let k = self.imm(); self.e(0x07, d, 0, 0, k) } _ => self.alu(d) }
                if rg != 0 { self.st(w, b, d, o); }
            }
            38..=42 => self.derive(),
            43..=45 => { let d = self.dst(); let v = match self.r.n(4) { 0 => self.r.next(), 1 => 1u64 << self.r.n(64), 2 => u64::MAX >> self.r.n(64), _ => self.r.n(300) as u64 }; self.lddw(d, v) }
            46..=48 => { // widen or narrow
                let d = self.dst();
                let s = self.any();
                if self.r.p(60) && self.v != 2 { self.e(0xbf, d, s, 0, 0) }
                let n = self.r.of(&[32, 32, 56, 48, 8, 63]);
                self.e(0x67, d, 0, 0, n);
                if self.r.p(15) { self.alu(d) }
                let op = self.r.of(&[0x77, 0xc7]);
                let m = if self.r.p(80) { n } else { self.r.n(64) as i32 };
                self.e(op, d, 0, 0, m);
                self.k[d as usize] = K::S;
            }
            49..=51 => { // length check, then subtract
                let c = self.dst();
                let k = 1 + self.r.n(16) as i32;
                if self.r.p(50) { self.e(0xb7, c, 0, 0, k + self.r.0 as i32 % 3); self.k[c as usize] = K::S; }
                let t = self.tails[self.r.0 as usize % self.tails.len()];
                self.j(0xa5, c, 0, k, t);
                for _ in 0..self.r.n(3) { if self.r.p(50) { self.derive() } else { self.mem_op() } }
                if self.v != 2 || self.r.p(50) { self.e(0x07, c, 0, 0, -k) } else { self.e(0x17, c, 0, 0, k) }
            }
            52..=54 => { // 0 or 1 from a condition
                let d = self.dst();
                let l = self.label();
                let (a, b) = if self.r.p(70) { (1, 0) } else { (self.imm(), self.imm()) };
                self.e(0xb7, d, 0, 0, a);
                self.k[d as usize] = K::S;
                if self.r.p(30) { let s = self.any(); let x = self.dst(); self.e(0xbf, x, s, 0, 0); self.k[x as usize] = self.k[s as usize]; }
                self.br(l);
                self.e(0xb7, d, 0, 0, b);
                self.bind(l);
            }
            55..=57 => { // syscall
                let i = if self.r.p(60) { 0 } else { 1 + self.r.n(2) };
                if i == 1 {
                    if let Some((b, rg, off)) = self.ptr() { if rg != 0 { let o = self.off_in(rg, off, 16); self.e(0xbf, 1, b, 0, 0); self.e(0x07, 1, 0, 0, o as i32); self.k[1] = K::S; } }
                }
                self.code.push(I { op: 0x85, d: 0, s: 0, o: 0, k: sys_hash(i) as i32, lbl: None, call: None });
                self.k[0] = K::S;
            }
            58..=61 => { // keep a register on the stack, or take one back
                if matches!(self.v, 1 | 2) { return; }
                if self.r.p(50) || self.spill.is_empty() {
                    let s = self.any();
                    let o = -8 * (1 + self.r.n(40) as i16);
                    self.st(8, 10, s, o);
                    let k = self.k[s as usize];
                    self.spill.retain(|x| x.0 != o);
                    self.spill.push((o, k));
                } else { let (o, k) = self.spill[self.r.0 as usize % self.spill.len()]; let d = self.dst(); self.ld(8, d, 10, o); self.k[d as usize] = k; }
            }
            62..=71 => { // if / else
                self.depth += 1;
                let (l, end) = (self.label(), self.label());
                self.br(l);
                let k0 = self.save();
                let sp = self.spill.clone();
                for _ in 0..self.r.n(4) { self.stmt() }
                let both = self.r.p(50);
                let mut ka = self.save();
                if both { self.j(0x05, 0, 0, 0, end); self.bind(l); self.k = k0; for _ in 0..self.r.n(4) { self.stmt() } self.bind(end); } else { self.bind(l); ka = k0; }
                self.join(ka);
                self.spill = sp;
                self.spill.clear();
                self.depth -= 1;
            }
            72..=77 => { let t = self.tails[self.r.0 as usize % self.tails.len()]; self.br(t) }
            78..=80 => { // switch
                let s = self.any();
                self.e(0x57, s, 0, 0, 3);
                self.k[s as usize] = K::S;
                let end = self.label();
                let ls: Vec<usize> = (0..3).map(|_| self.label()).collect();
                for (i, &l) in ls.iter().enumerate() { self.j(0x15, s, 0, i as i32, l) }
                let k0 = self.save();
                let mut out = k0;
                self.depth += 2;
                for &l in &ls { self.bind(l); self.k = k0; for _ in 0..1 + self.r.n(2) { self.stmt() } let t = self.save(); self.k = out; self.join(t); out = self.save(); if self.r.p(80) { self.j(0x05, 0, 0, 0, end) } }
                self.depth -= 2;
                self.k = out;
                for i in 0..11 { if matches!(self.k[i], K::Small(_)) { self.k[i] = K::S } }
                self.bind(end);
                self.spill.clear();
            }
            81..=92 => self.looop(),
            _ => self.call(),
        }
    }
    fn call(&mut self) {
        if self.in_fn && self.r.p(70) { return; }
        let f = self.r.n(self.fns.len());
        for i in 0..2 + self.r.n(3) { if self.r.p(30) { if let Some((b, ..)) = self.ptr() { self.e(0xbf, 1 + i as u8, b, 0, 0); self.k[1 + i] = self.k[b as usize]; } } }
        if self.r.p(12) {
            let c = self.dst();
            let l = self.fns[f];
            self.code.push(I { op: 0x18, d: c, s: 0, o: 0, k: 0, lbl: None, call: Some(l) });
            self.e(0, 0, 0, 0, 1);
            if self.v == 2 { self.code.pop(); let n = self.code.len() - 1; self.code[n].op = 0xb4; self.e(0xf7, c, 0, 0, 1); }
            match self.v { 2 => self.e(0x8d, 0, c, 0, 0), 3 | 4 => self.e(0x8d, c, 0, 0, 0), _ => self.e(0x8d, 0, 0, 0, c as i32) }
        } else {
            self.code.push(I { op: 0x85, d: 0, s: 1, o: 0, k: 0, lbl: None, call: Some(self.fns[f]) });
        }
        for i in 0..6 { self.k[i] = K::S; }
    }
    fn looop(&mut self) {
        self.depth += 1;
        let (head, end) = (self.label(), self.label());
        let n = match self.r.n(6) { 0 => 1, 1 => 2, 2 => 3, 3 => 4 + self.r.n(6) as i64, _ => 8 + self.r.n(20) as i64 };
        let p = [self.ptr(), self.ptr(), self.ptr()];
        let mut free: Vec<u8> = (0..10u8).filter(|&i| !p.iter().flatten().any(|q| q.0 == i)).collect();
        for i in (1..free.len()).rev() { let j = self.r.n(i + 1); free.swap(i, j); }
        let (i, t, u, lim) = (free[0], free[1], free[2], free[3]);
        let w = self.r.of(&[1usize, 1, 1, 2, 4, 8, 8, 8]);
        // counter: up by one, up by the width, or down
        let (start, step, stop) = match self.r.n(5) { 0 | 1 => (0, 1, n), 2 => (0, w as i64, n * w as i64), 3 => (n, -1, 0), _ => (self.r.n(3) as i64, 1, n) };
        let limit_in_reg = self.r.p(50);
        if limit_in_reg { self.e(0xb7, lim, 0, 0, stop as i32); self.k[lim as usize] = K::S; }
        if start == 0 && self.r.p(20) { self.e(0xaf, i, i, 0, 0) } else { self.e(0xb7, i, 0, 0, start as i32) }
        self.k[i as usize] = K::S;
        let top_test = self.r.p(35);
        let signed = self.r.p(20);
        let up = step > 0;
        let bc = if self.v >= 3 && self.r.p(15) { 6 } else { 5 };
        // leave when i has reached the limit
        let (leave, stay) = if self.r.p(40) { (0x10u8, 0x50u8) } else if up { if signed { (0x70, 0xc0) } else { (0x30, 0xa0) } } else if signed { (0xd0, 0x60) } else { (0xb0, 0x20) };
        let test = |g: &mut Self, op: u8, l: usize| if limit_in_reg { g.j(op | bc | 8, i, lim, 0, l) } else { g.j(op | bc, i, 0, stop as i32, l) };
        let (rg_a, off_a) = p[0].map_or((3, 0), |q| (q.1, q.2));
        let (rg_b, off_b) = p[1].map_or((3, 0), |q| (q.1, q.2));
        let _ = (rg_a, off_a, off_b);
        let (a, b) = (p[0].map_or(1, |q| q.0), p[1].map_or(1, |q| q.0));
        let ptr_step = self.r.p(45); // walk the addresses themselves
        self.bind(head);
        if top_test { test(self, leave, end) }
        let can_store = rg_b != 0;
        let mut k_after = self.k;
        for q in [t, u, i, lim] { k_after[q as usize] = K::S; }
        let idx = |g: &mut Self, base: u8, tmp: u8| { // tmp = base + i (scaled)
            g.e(0xbf, tmp, base, 0, 0);
            if w > 1 && step.abs() == 1 && g.r.p(70) {
                let x = if tmp == t { u } else { t };
                g.e(0xbf, x, i, 0, 0);
                g.e(0x67, x, 0, 0, w.trailing_zeros() as i32);
                g.e(0x0f, tmp, x, 0, 0);
            } else { g.e(0x0f, tmp, i, 0, 0); }
        };
        let bo = if self.r.p(70) { 0i16 } else { self.r.n(9) as i16 - 2 };
        match self.r.n(9) {
            0 | 1 => { // copy
                if ptr_step { self.ld(w, t, a, bo); if can_store { self.st(w, b, t, bo); } }
                else { idx(self, a, u); self.ld(w, u, u, bo); idx(self, b, t); if w == 1 || step.abs() != 1 { if can_store { self.st(w, t, u, bo) } } }
            }
            2 => { // compare, leave at the first difference
                if ptr_step { self.ld(w, t, a, bo); self.ld(w, u, b, bo); } else { idx(self, a, t); self.ld(w, t, t, bo); self.e(0xbf, u, b, 0, 0); self.e(0x0f, u, i, 0, 0); self.ld(w, u, u, bo); }
                let out = if self.r.p(60) { end } else { let n = self.tails.len(); self.tails[self.r.n(n)] };
                let op = self.r.of(&[0x5du8, 0x5d, 0x2d, 0xad, 0x1d]);
                self.j(op, t, u, 0, out);
            }
            3 => { // fill
                if can_store { if ptr_step { if self.r.p(50) { self.sti(w, b, bo, 0) } else { self.st(w, b, i, bo) } } else { idx(self, b, t); self.sti(w, t, bo, 7) } }
            }
            4 => { // sum
                if ptr_step { self.ld(w, t, a, bo) } else { idx(self, a, t); self.ld(w, t, t, bo) }
                self.e(0x0f, 0, t, 0, 0);
                if self.r.p(40) { self.e(0xa7, 0, 0, 0, 0x55); }
                if self.r.p(30) { self.e(0x27 | if self.v == 2 { 0x80 } else { 0 }, 0, 0, 0, 31); if self.v == 2 { self.code.pop(); } }
                k_after[0] = K::S;
            }
            5 => { // early end on a value
                if ptr_step { self.ld(w, t, a, bo) } else { idx(self, a, t); self.ld(w, t, t, bo) }
                let k = self.r.of(&[0, 0, 1, 7, 255]);
                let op = self.r.of(&[0x15u8, 0x25, 0xa5]);
                self.j(op, t, 0, k, end);
            }
            _ => { // anything that leaves the loop's own registers alone
                let keep = self.k;
                for q in [i, lim] { self.k[q as usize] = K::P { rg: 0, off: 1 << 40 }; }
                let hot = std::mem::replace(&mut self.hot, vec![t, u, a, b]);
                let from = self.code.len();
                for _ in 0..1 + self.r.n(4) { self.stmt() }
                // put back what the body must not touch
                for q in from..self.code.len() {
                    let c = self.code[q];
                    let writes = matches!(c.op & 7, 0 | 1 | 4 | 7) && !(self.v == 2 && matches!(c.op, 0x27 | 0x2f | 0x37 | 0x3f | 0x87 | 0x8f | 0x97 | 0x9f));
                    if writes && (c.d == i || c.d == lim) && !(c.op == 0 && q > 0) { self.code[q].d = t; }
                    for x in [&mut self.code[q].s] { if (*x == i || *x == lim) && c.op & 7 == 1 { *x = a; } }
                }
                self.hot = hot;
                let now = self.k;
                self.k = keep;
                self.join(now);
                for q in 0..11 { if !matches!(self.k[q], K::P { .. }) { k_after[q] = K::S; } }
            }
        }
        if ptr_step {
            let s = w as i32;
            if self.r.p(80) { self.e(0x07, a, 0, 0, s); k_after[a as usize] = K::S; }
            if b != a && self.r.p(80) { self.e(0x07, b, 0, 0, s); k_after[b as usize] = K::S; }
        }
        if step < 0 && self.r.p(40) && self.v != 2 { self.e(0x17, i, 0, 0, -step as i32) } else { self.e(0x07, i, 0, 0, step as i32) }
        if self.r.p(10) { self.stmt() }
        if top_test { self.j(0x05, 0, 0, 0, head) }
        else if self.r.p(30) { test(self, leave, end); if self.r.p(20) { let d = self.r.of(&[t, u]); self.alu(d) } self.j(0x05, 0, 0, 0, head) }
        else { test(self, stay, head) }
        self.bind(end);
        self.k = k_after;
        for q in 0..10 { if let K::P { off, .. } = self.k[q] { if off >= 1 << 40 { self.k[q] = K::S } } }
        self.spill.clear();
        self.depth -= 1;
    }
    fn body(&mut self, n: usize) { for _ in 0..n { self.stmt() } }
}

pub struct Shape { pub split: bool, pub soft: bool }

pub fn case(seed: u64, force_ver: Option<u8>) -> (Case, Shape) {
    let mut r = Rng(seed.wrapping_mul(0x2545F4914F6CDD1D) ^ 0x1234_5678);
    let v = force_ver.unwrap_or_else(|| r.of(&[0u8, 0, 0, 3, 3, 1, 2]));
    let fill = |r: &mut Rng, n: usize| -> Vec<u8> {
        let style = r.n(4);
        (0..n).map(|i| match style { 0 => 0, 1 => i as u8, 2 => r.n(3) as u8, _ => r.next() as u8 }).collect()
    };
    let split = r.p(45);
    let sz = |r: &mut Rng| match r.n(6) { 0 => r.n(20), 1 => 8 * (1 + r.n(8)), 2 => 128, _ => 200 + r.n(600) };
    let (ro_n, heap_n) = (sz(&mut r).max(1), sz(&mut r).max(1));
    let mut mem: Mem = vec![
        Region::new(if v >= 3 { RO0 } else { TEXT }, &fill(&mut r, ro_n), false),
        Region::new(STACK, &vec![0u8; 64 * 4096], true),
        Region::new(HEAP, &fill(&mut r, heap_n), true),
    ];
    if split {
        let mut at = INPUT + [0u64, 0, 0x100000 - 300, 0x2000][r.n(4)];
        for i in 0..3 {
            let n = sz(&mut r).max(1);
            mem.push(Region::new(at, &fill(&mut r, n), i != 1 || r.p(50)));
            at += n as u64 + [0u64, 0, 8, 10240, 0x100000][r.n(5)];
        }
    } else { let n = 300 + r.n(700); mem.push(Region::new(INPUT, &fill(&mut r, n), true)); }
    let sizes: Vec<i64> = mem.iter().map(|m| m.len() as i64).collect();
    let mut g = G { r, v, code: vec![], lbl: vec![], k: [K::S; 11], sizes, fns: vec![], tails: vec![], in_fn: false, depth: 0, spill: vec![], hot: vec![] };
    for _ in 0..2 + g.r.n(3) { let l = g.label(); g.tails.push(l); }
    for _ in 0..1 + g.r.n(4) { let l = g.label(); g.fns.push(l); }
    // registers on entry
    let mut regs = [0u64; 10];
    for i in 0..10 {
        if g.r.p(50) {
            let rg = g.r.of(&[3usize, 3, 3, mem.len() - 1, mem.len() - 1, 2, 1, 0]);
            let off = if g.r.p(60) { 0 } else { (g.r.n(mem[rg].len().min(100)) & !7) as i64 };
            regs[i] = mem[rg].va + off as u64;
            g.k[i] = K::P { rg, off };
        } else { let s = g.r.n(20) as i64; regs[i] = match g.r.n(4) { 0 => g.r.next(), _ => s as u64 }; g.k[i] = K::Small(s); }
    }
    if g.r.p(50) { g.hot = (0..3 + g.r.n(3)).map(|_| g.r.n(10) as u8).collect(); }
    let before = g.r.p(30); // callees first, as the linker does
    let fns = g.fns.clone();
    let k_in = g.k;
    let emit_fns = |g: &mut G| for (q, &f) in fns.iter().enumerate() {
        g.bind(f);
        g.in_fn = true;
        g.k = [K::S; 11];
        g.spill.clear();
        let w = g.r.n(4);
        if w > 0 || q > 0 { let n = g.r.n(6); g.body(n); }
        g.e(if g.v >= 3 { 0x95 } else { 0x95 }, 0, 0, 0, 0);
        g.in_fn = false;
    };
    if before { emit_fns(&mut g); }
    let entry = g.code.len();
    g.k = k_in;
    g.spill.clear();
    let n = 2 + g.r.n(14);
    g.body(n);
    // leave every register where the comparison sees it
    let soft = !g.r.p(80);
    if !soft {
        let p = g.r.n(2);
        let b = if p == 0 { HEAP } else { mem[3].va };
        let big = if p == 0 { heap_n } else { mem[3].len() } >= 88 && (p == 0 || mem[3].w);
        if big { for q in 0..10 { if !matches!(g.v, 1 | 2) { g.st(8, 10, q, -3000 - 8 * q as i16); } }
            if !matches!(g.v, 1 | 2) { g.lddw(1, b); for q in 0..10 { g.ld(8, 2, 10, -3000 - 8 * q as i16); g.st(8, 1, 2, 8 * q as i16); } }
            else { for q in 2..10 { g.e(0x0f, 0, q, 0, 0); g.e(0x67, 0, 0, 0, 3); g.e(0xaf, 0, q, 0, 0); } } }
    }
    if g.r.p(50) && soft { } else { for q in 1..10 { g.e(0xaf, 0, q, 0, 0); g.e(0x07, 0, 0, 0, q as i32); } }
    if g.r.p(97) { g.e(0x95, 0, 0, 0, 0); }
    let tails = g.tails.clone();
    for (q, &t) in tails.iter().enumerate() {
        g.bind(t);
        if g.r.p(40) { let k = g.r.n(4); for _ in 0..k { g.depth = 3; g.k = [K::S; 11]; let d = g.r.n(10) as u8; g.alu(d); } }
        if q > 0 && g.r.p(25) { let l = tails[g.r.n(q)]; g.j(0x05, 0, 0, 0, l); continue; }
        if g.r.p(60) { g.e(0xb7, 0, 0, 0, 100 + q as i32); }
        g.e(0x95, 0, 0, 0, 0);
    }
    if !before { emit_fns(&mut g); }
    let mut text = Vec::with_capacity(g.code.len() * 8);
    for (pc, i) in g.code.iter().enumerate() {
        let mut i = *i;
        if let Some(l) = i.lbl { i.o = (g.lbl[l].unwrap() as i64 - pc as i64 - 1) as i16; }
        if let Some(f) = i.call { let t = g.lbl[f].unwrap() as i64; i.k = if i.op == 0x85 { (t - pc as i64 - 1) as i32 } else { (t * 8) as i32 }; }
        text.extend([i.op, i.d | i.s << 4]);
        text.extend(i.o.to_le_bytes());
        text.extend(i.k.to_le_bytes());
    }
    // now and then a small accident
    if g.r.p(15) {
        for _ in 0..1 + g.r.n(3) {
            let pc = g.r.n(text.len() / 8);
            match g.r.n(4) {
                0 => text[pc * 8 + 1] = (g.r.n(10) | g.r.n(11) << 4) as u8,
                1 => { let o = g.r.n(17) as i16 - 8; text[pc * 8 + 2..pc * 8 + 4].copy_from_slice(&o.to_le_bytes()) }
                2 => { let k = g.imm(); text[pc * 8 + 4..pc * 8 + 8].copy_from_slice(&k.to_le_bytes()) }
                _ => { let q = g.r.n(text.len() / 8); let (a, b) = (pc * 8, q * 8); for z in 0..8 { text.swap(a + z, b + z) } }
            }
        }
    }
    let mut pc = 0;
    while pc < text.len() / 8 {
        let b = &mut text[pc * 8..];
        if b[0] == 0x85 { let own = (0..3).any(|i| b[4..8] == sys_hash(i).to_le_bytes()); b[1] = if own { 0 } else { 0x10 }; }
        if b[0] == 0x18 && v != 2 && b.len() > 8 { b[9] = 0; b[10] = 0; b[11] = 0; pc += 1; }
        pc += 1;
    }
    let cu = match g.r.n(10) { 0 | 1 => 1 + g.r.n(60) as u64, 2 => 1 + g.r.n(400) as u64, _ => 20_000 };
    (Case { ver: v, text, entry, regs, cu, mem }, Shape { split, soft })
}
