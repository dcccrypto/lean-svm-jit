mod engines;
mod gen;
mod real;
use engines::*;
use std::io::Write;

fn dis(c: &Case) -> String {
    let n = c.text.len() / 8;
    let mut s = String::new();
    for pc in 0..n {
        let b = &c.text[pc * 8..pc * 8 + 8];
        let o = i16::from_le_bytes([b[2], b[3]]);
        let k = i32::from_le_bytes(b[4..8].try_into().unwrap());
        s += &format!("{}{pc:4}: {:02x} d{} s{} o{:<6} k{:#x} ({k})  -> {}\n", if pc == c.entry { ">" } else { " " }, b[0], b[1] & 15, b[1] >> 4, o, k, pc as i64 + 1 + o as i64);
    }
    s
}

/// What is different, if anything. `exact`: also compare the budget and the point of a failure.
fn diff(c: &Case, want: &Res, wm: &Mem, got: &Res, gm: &Mem, exact: bool) -> Option<String> {
    if gm.iter().any(|r| !r.canary_ok()) { return Some("WROTE OUTSIDE".into()); }
    if want.out != got.out {
        // without exact metering a block that runs out of budget may fail in another way first, and the reverse
        let both_fail = want.out != Out::Ok && got.out != Out::Ok;
        if !exact && both_fail { return None; }
        return Some(format!("outcome {:?} ({}) / {:?} ({})", want.out, want.note, got.out, got.note));
    }
    if want.out == Out::Ok {
        if want.r0 != got.r0 { return Some(format!("r0 {:#x} / {:#x}", want.r0, got.r0)); }
        if want.cu != got.cu { return Some(format!("cu {} / {}", want.cu, got.cu)); }
        for (i, (a, b)) in wm.iter().zip(gm).enumerate() {
            if i == 1 && c.ver == 255 { continue; }
            if let Some(at) = a.data().iter().zip(b.data()).position(|(x, y)| x != y) { return Some(format!("memory region {i} at {at}")); }
        }
    }
    if want.sys != got.sys {
        let k = want.sys.iter().zip(&got.sys).position(|(a, b)| a != b).unwrap_or(want.sys.len().min(got.sys.len()));
        if exact || want.out == Out::Ok { return Some(format!("syscall {k}: {:?} / {:?}", want.sys.get(k), got.sys.get(k))); }
    }
    if exact && want.out != Out::Ok && want.cu != got.cu { return Some(format!("cu after {:?} {} / {}", want.out, want.cu, got.cu)); }
    None
}

const ENG: [&str; 11] = ["sbpf-eager", "sbpf-lazy", "sbpf-eager-cow", "sbpf-lazy-cow", "sbpf-lazy-tagged", "opt-eager", "opt-lazy", "arm-eager", "arm-lazy", "arm-eager-cow", "arm-lazy-cow"];
struct Stat { ok: u64, fail: u64, refused: u64, comp: [u64; 11] }

/// Returns (engine, difference) pairs.
fn check(c: &Case, only: Option<usize>, st: &mut Stat) -> Vec<(usize, String)> {
    let mut out = vec![];
    let mut wm = c.mem.clone();
    let want = match reference(c, &mut wm, false) { Ok(w) => w, Err(_) => { st.refused += 1; return out } };
    if want.out == Out::Ok { st.ok += 1 } else { st.fail += 1 }
    for e in 0..11 {
        if only.is_some_and(|o| o != e) { continue; }
        let mut m = c.mem.clone();
        #[cfg(not(target_arch = "aarch64"))]
        if e >= 7 { continue; }
        #[cfg(target_arch = "aarch64")]
        if e >= 7 {
            match compile_arm(c, e & 1 == 0) {
                Err(x) => { st.comp[e] += 1; out.push((e, format!("compile {x}"))) }
                Ok(p) => { let got = run_arm(c, &p, &mut m, e >= 9); if let Some(d) = diff(c, &want, &wm, &got, &m, true) { out.push((e, d)); } }
            }
            continue;
        }
        if e < 5 {
            match compile_b(c, matches!(e, 1 | 3 | 4), e == 4) {
                Err(x) => { st.comp[e] += 1; if !x.contains("Unsupp") || true { out.push((e, format!("compile {x}"))) } }
                Ok(p) => {
                    let got = run_b(c, &p, &mut m, matches!(e, 2 | 3));
                    if let Some(d) = diff(c, &want, &wm, &got, &m, true) { out.push((e, d)); }
                    if e == 1 { // the same compiled code a second time
                        let mut m2 = c.mem.clone();
                        let g2 = run_b(c, &p, &mut m2, false);
                        if let Some(d) = diff(c, &want, &wm, &g2, &m2, true) { out.push((e, format!("second run: {d}"))); }
                    }
                }
            }
        } else {
            if c.mem.len() > 4 { continue; }
            // v0 under opt_jit has frames 8192 apart
            let (w2, wm2);
            let (want, wm) = if c.ver == 0 {
                let mut x = c.mem.clone();
                match reference(c, &mut x, true) { Ok(w) => { w2 = w; wm2 = x; (&w2, &wm2) } Err(_) => continue }
            } else { (&want, &wm) };
            // give it the long stack it asks for
            if c.ver == 0 { m[1] = Region::new(STACK, &vec![0u8; 64 * 8192], true); }
            match compile_c(c, e == 5) {
                Err(x) => { st.comp[e] += 1; out.push((e, format!("compile {x}"))) }
                Ok(p) => {
                    let got = run_c(c, &p, &mut m);
                    if want.note.contains("stack frame") || want.note.contains("in stack region") { continue; }
                    if c.ver == 0 { let s = m[1].data(); let mut v = Vec::with_capacity(64 * 4096); for f in 0..64 { v.extend_from_slice(&s[f * 8192..f * 8192 + 4096]); } let ok = m[1].canary_ok(); m[1] = Region::new(STACK, &v, true); if !ok { out.push((e, "WROTE OUTSIDE".into())); } }
                    if let Some(d) = diff(c, want, wm, &got, &m, false) { out.push((e, d)); }
                }
            }
        }
    }
    out
}

fn nop(t: &mut [u8], pc: usize) { t[pc * 8..pc * 8 + 8].copy_from_slice(&[0xbf, 0, 0, 0, 0, 0, 0, 0]) }
/// Take instructions out as long as the difference stays.
fn shrink(c: &Case, e: usize) -> Case {
    let class = |d: &str| d.split(|x: char| x.is_ascii_digit() || x == '(').next().unwrap_or("").to_string();
    let mut st = Stat { ok: 0, fail: 0, refused: 0, comp: [0; 11] };
    let first = check(c, Some(e), &mut st);
    let Some(f) = first.first().map(|x| class(&x.1)) else { return c.clone() };
    let mut same = |c: &Case| check(c, Some(e), &mut st).iter().any(|x| class(&x.1) == f);
    let mut c = c.clone();
    for _ in 0..4 {
        let n = c.text.len() / 8;
        let mut changed = false;
        for len in [2048, 512, 128, 32, 16, 8, 4, 2, 1] {
            let mut pc = n as i64 - len;
            while pc >= 0 { // really delete, and move the jumps
                if let Some(d) = cut(&c, pc as usize, len as usize) { if same(&d) { c = d; changed = true; } }
                pc -= (len / 2).max(1);
                pc = pc.min(c.text.len() as i64 / 8 - len);
            }
        }
        for pc in 0..c.text.len() / 8 { let mut d = c.clone(); nop(&mut d.text, pc); if d.text != c.text && same(&d) { c = d; changed = true; } }
        for i in 0..10 { let mut d = c.clone(); d.regs[i] = 0; if c.regs[i] != 0 && same(&d) { c = d; changed = true; } }
        if !changed { break; }
    }
    c
}
fn cut(c: &Case, at: usize, len: usize) -> Option<Case> {
    let n = c.text.len() / 8;
    if at + len > n || n <= len || (c.entry >= at && c.entry < at + len) { return None; }
    let mv = |t: i64| -> i64 { if t <= at as i64 { t } else if t < (at + len) as i64 { at as i64 } else { t - len as i64 } };
    let mut t = vec![];
    let mut hi = false;
    for pc in 0..n {
        let mut b: [u8; 8] = c.text[pc * 8..pc * 8 + 8].try_into().unwrap();
        let here = mv(pc as i64);
        if !hi {
            let cls = b[0] & 7;
            if (cls == 5 || (cls == 6 && c.ver >= 3)) && !matches!(b[0], 0x85 | 0x8d | 0x95) {
                let o = i16::from_le_bytes([b[2], b[3]]) as i64;
                let o = mv(pc as i64 + 1 + o) - here - 1;
                b[2..4].copy_from_slice(&(o as i16).to_le_bytes());
            } else if b[0] == 0x85 && b[1] >> 4 == 1 {
                let k = i32::from_le_bytes(b[4..8].try_into().unwrap()) as i64;
                b[4..8].copy_from_slice(&((mv(pc as i64 + 1 + k) - here - 1) as i32).to_le_bytes());
            } else if b[0] == 0x18 && c.text.get(pc * 8 + 12) == Some(&1) && c.text[pc * 8 + 13..pc * 8 + 16] == [0, 0, 0] {
                let k = i32::from_le_bytes(b[4..8].try_into().unwrap()) as i64;
                b[4..8].copy_from_slice(&((mv(k / 8) * 8) as i32).to_le_bytes());
            }
        }
        hi = !hi && b[0] == 0x18 && c.ver != 2;
        if pc < at || pc >= at + len { t.extend(b); }
    }
    let mut d = c.clone();
    d.entry = mv(c.entry as i64) as usize;
    d.text = t;
    Some(d)
}

/// The last syscalls and the end of both runs.
fn both(c: &Case, e: usize) -> String {
    let (mut m, mut s) = (c.mem.clone(), String::new());
    let mut show = |who: &str, r: &Res, m: &Mem| {
        s += &format!("  {who}: {:?} {} cu left {} syscalls {}\n", r.out, r.note, r.cu, r.sys.len());
        for x in r.sys.iter().rev().take(2) {
            let text = m.iter().find(|g| x[1] >= g.va && x[1] - g.va + x[2] <= g.len() as u64 && x[2] < 300).map(|g| String::from_utf8_lossy(&g.data()[(x[1] - g.va) as usize..(x[1] - g.va + x[2]) as usize]).to_string());
            s += &format!("    {} {:x?} {:?}\n", String::from_utf8_lossy(SYS[x[0] as usize]), &x[1..6], text);
        }
    };
    if let Ok(r) = reference(c, &mut m, false) { show("interpreter", &r, &m); }
    if e < 5 { let mut m = c.mem.clone(); if let Ok(p) = compile_b(c, matches!(e, 1 | 3 | 4), e == 4) { let r = run_b(c, &p, &mut m, matches!(e, 2 | 3)); show(ENG[e], &r, &m); } }
    s
}

/// Put dead code between blocks, so that jumps become long, and let some ends be a panic.
fn stretch(c: &Case, seed: u64) -> Case {
    let mut r = gen::Rng(seed.wrapping_mul(0xD1B54A32D192ED03) ^ 0x3C3C);
    for _ in 0..4 { r.next(); }
    let mut c = c.clone();
    let n = c.text.len() / 8;
    let (mut ends, mut hi) = (vec![], false);
    for pc in 0..n {
        let op = c.text[pc * 8];
        if !hi && matches!(op, 0x95 | 0x05) { ends.push(pc); }
        hi = !hi && op == 0x18 && c.ver != 2;
    }
    if r.p(50) {
        let few = r.p(70);
        for &pc in &ends {
            if c.text[pc * 8] == 0x95 && r.p(if few { 15 } else { 40 }) {
                c.text[pc * 8..pc * 8 + 8].copy_from_slice(&[0x85, 0, 0, 0, 0, 0, 0, 0]);
                c.text[pc * 8 + 4..pc * 8 + 8].copy_from_slice(&sys_hash(if r.p(50) { 7 } else { 8 }).to_le_bytes());
            }
        }
    }
    if r.p(70) && !ends.is_empty() {
        let mut at: Vec<usize> = (0..1 + r.n(3)).map(|_| ends[r.n(ends.len())] + 1).collect();
        at.sort();
        at.dedup();
        for &p in at.iter().rev() {
            if p >= c.text.len() / 8 { continue; }
            let k = r.of(&[100usize, 200, 240, 260, 300, 1100]);
            c = put(&c, p, k);
        }
    }
    c
}
/// `len` dead instructions in front of `at`; nothing falls into `at`.
fn put(c: &Case, at: usize, len: usize) -> Case {
    let mv = |t: i64| if t >= at as i64 { t + len as i64 } else { t };
    let (mut t, mut hi) = (vec![], false);
    for pc in 0..c.text.len() / 8 {
        if pc == at { for _ in 0..len { t.extend([0x95u8, 0, 0, 0, 0, 0, 0, 0]); } }
        let mut b: [u8; 8] = c.text[pc * 8..pc * 8 + 8].try_into().unwrap();
        let here = mv(pc as i64);
        if !hi {
            let cls = b[0] & 7;
            if (cls == 5 || (cls == 6 && c.ver >= 3)) && !matches!(b[0], 0x85 | 0x8d | 0x95) {
                let o = i16::from_le_bytes([b[2], b[3]]) as i64;
                b[2..4].copy_from_slice(&((mv(pc as i64 + 1 + o) - here - 1) as i16).to_le_bytes());
            } else if b[0] == 0x85 && b[1] >> 4 == 1 {
                let k = i32::from_le_bytes(b[4..8].try_into().unwrap()) as i64;
                b[4..8].copy_from_slice(&((mv(pc as i64 + 1 + k) - here - 1) as i32).to_le_bytes());
            } else if b[0] == 0x18 && c.text.get(pc * 8 + 12) == Some(&1) && c.text[pc * 8 + 13..pc * 8 + 16] == [0, 0, 0] {
                let k = i32::from_le_bytes(b[4..8].try_into().unwrap()) as i64;
                b[4..8].copy_from_slice(&((mv(k / 8) * 8) as i32).to_le_bytes());
            }
        }
        hi = !hi && b[0] == 0x18 && c.ver != 2;
        t.extend(b);
    }
    let mut d = c.clone();
    d.entry = mv(c.entry as i64) as usize;
    d.text = t;
    d
}

fn report(seed: u64, c: &Case, all: &[(usize, String)]) -> String {
    let mut s = format!("=== seed {seed} v{} cu {} entry {} regs {:x?}\n", c.ver, c.cu, c.entry, c.regs);
    for r in &c.mem { s += &format!("  region {:#x} len {} w {}\n", r.va, r.len(), r.w); }
    for (e, d) in all { s += &format!("  {}: {d}\n", ENG[*e]); }
    s + &dis(c)
}

#[allow(non_snake_case)]
fn WRAPS() -> u64 { lean_svm_jit::sbpf_jit::WRAPS.load(std::sync::atomic::Ordering::Relaxed) }
fn main() {
    let a: Vec<String> = std::env::args().collect();
    let get = |k: &str| a.iter().position(|x| x == k).and_then(|i| a.get(i + 1)).cloned();
    let (from, n): (u64, u64) = (get("--from").map_or(0, |x| x.parse().unwrap()), get("--n").map_or(1000, |x| x.parse().unwrap()));
    let ver = get("--ver").map(|x| x.parse().unwrap());
    let only = get("--eng").map(|x| x.parse().unwrap());
    let (out, last) = (get("--out").unwrap_or("out.txt".into()), get("--last").unwrap_or("last.txt".into()));
    if let Some(p) = get("--asm") { // lines: name | ver | entry | r1=..,r5=.. | op d s o k; op d s o k; ...
        for l in std::fs::read_to_string(p).unwrap().lines().filter(|l| !l.trim().is_empty() && !l.starts_with('#')) {
            let f: Vec<&str> = l.split('|').map(|x| x.trim()).collect();
            let num = |s: &str| -> i64 { let (n, s) = if let Some(s) = s.strip_prefix('-') { (-1, s) } else { (1, s) }; n * if let Some(h) = s.strip_prefix("0x") { i64::from_str_radix(h, 16).unwrap() } else { s.parse().unwrap() } };
            let mut text = vec![];
            for i in f[4].split(';').map(|x| x.trim()).filter(|x| !x.is_empty()) {
                let w: Vec<&str> = i.split_whitespace().collect();
                text.extend([u8::from_str_radix(w[0], 16).unwrap(), num(w[1]) as u8 | (num(w[2]) as u8) << 4]);
                text.extend((num(w[3]) as i16).to_le_bytes());
                text.extend((num(w[4]) as i32).to_le_bytes());
            }
            let mut regs = [0u64; 10];
            for r in f[3].split(',').filter(|x| !x.is_empty()) { let (a, b) = r.split_once('=').unwrap(); regs[a.trim()[1..].parse::<usize>().unwrap()] = num(b.trim()) as u64; }
            let ver: u8 = f[1].parse().unwrap();
            let mem = vec![Region::new(if ver >= 3 { 0 } else { TEXT }, &[7u8; 128], false), Region::new(STACK, &vec![0u8; 64 * 4096], true), Region::new(HEAP, &vec![0u8; 4096], true), Region::new(INPUT, &vec![0u8; 1024], true)];
            let c = Case { ver, text, entry: f[2].parse().unwrap(), regs, cu: get("--cu").map_or(20000, |x| x.parse().unwrap()), mem };
            let mut st = Stat { ok: 0, fail: 0, refused: 0, comp: [0; 11] };
            let d = check(&c, None, &mut st);
            let mut m = c.mem.clone();
            let r = reference(&c, &mut m, false);
            println!("{:<44} v{ver} interpreter {:?}: {}", f[0], r.map(|r| (r.out, r.r0, r.cu)), if d.is_empty() { "all same".into() } else { d.iter().map(|(e, d)| format!("{}: {d}", ENG[*e])).collect::<Vec<_>>().join(" | ") });
        }
        return;
    }
    let files = get("--real").map_or(vec![], |d| real::load(&d));
    let whole = a.iter().any(|x| x == "--whole");
    if let Some(w) = get("--words") { // account data as decimal words; --show a,b: which words to print
        let words: Vec<u64> = w.split(',').map(|x| x.trim().parse().unwrap()).collect();
        let show: Vec<usize> = get("--show").unwrap().split(',').map(|x| x.parse().unwrap()).collect();
        for f in &files {
            let c = real::one(f, &words);
            let at = |m: &Mem| show.iter().map(|i| u64::from_le_bytes(m[3].data()[96 + i * 8..104 + i * 8].try_into().unwrap())).collect::<Vec<_>>();
            let mut m = c.mem.clone();
            let r = reference(&c, &mut m, false).unwrap();
            println!("v{} {:<18} {:?} r0 {} cu left {} result {:?}", c.ver, "interpreter", r.out, r.r0, r.cu, at(&m));
            for e in 0..7 {
                let mut m = c.mem.clone();
                if e >= 5 && c.ver == 0 { m[1] = Region::new(STACK, &vec![0u8; 64 * 8192], true); }
                let r = if e < 5 { let p = compile_b(&c, matches!(e, 1 | 3 | 4), e == 4).unwrap(); run_b(&c, &p, &mut m, matches!(e, 2 | 3)) } else { let p = compile_c(&c, e == 5).unwrap(); run_c(&c, &p, &mut m) };
                println!("v{} {:<18} {:?} r0 {} cu left {} result {:?}", c.ver, ENG[e], r.out, r.r0, r.cu, at(&m));
            }
        }
        return;
    }
    if let Some(k) = get("--each") {
        let (mut runs, mut ok, mut bad) = (0u64, 0u64, std::collections::BTreeMap::<(String, usize, String), (u64, String)>::new());
        let show = std::env::var_os("SHOW").is_some();
        real::each(&files, k.parse().unwrap(), |name, at, c| {
            let name = name.rsplit('/').next().unwrap().to_string();
            if show { eprintln!("FN {name} {at}"); }
            let mut st = Stat { ok: 0, fail: 0, refused: 0, comp: [0; 11] };
            let d = check(c, only, &mut st);
            runs += 1; ok += st.ok;
            for (e, d) in d { let k = d.chars().filter(|c| !c.is_ascii_digit()).take(20).collect::<String>(); bad.entry((name.clone(), at, format!("{} {k}", ENG[e]))).or_insert((0, d)).0 += 1; }
        });
        for ((n, at, e), (k, d)) in &bad { println!("DIFF {n} fn {at} {e} x{k}: {d}"); }
        println!("EACH runs {runs} ok {ok} differing {}", bad.len());
        return;
    }
    if let Some(t) = get("--threads") { // many threads on one lazily compiled program, compiled anew each round; --gen: random programs
        let t: u64 = t.parse().unwrap();
        let rounds: u64 = get("--rounds").map_or(1, |x| x.parse().unwrap());
        let random = a.iter().any(|x| x == "--gen");
        let (mut runs, mut oks, mut ndiff) = (0u64, 0u64, 0u64);
        let t0 = std::time::Instant::now();
        for r in 0..rounds {
            let base = from + r * 1000;
            let k = (r % files.len().max(1) as u64) as usize;
            let make = |seed: u64| -> Case { if random { let mut c = gen::case(base, ver).0; if seed != base { c.cu = 1 + seed.wrapping_mul(0x9E3779B97F4A7C15) % c.cu.max(2) } c } else { real::whole_of(seed, &files, Some(k)).unwrap() } };
            let c0 = make(base);
            if reference(&c0, &mut c0.mem.clone(), false).is_err() { continue; }
            let Ok(p) = compile_b(&c0, true, false) else { continue };
            let cases: Vec<Vec<(Case, Res, Mem)>> = (0..t).map(|i| (0..n).map(|j| { let c = make(base + i * n + j); let mut wm = c.mem.clone(); let w = reference(&c, &mut wm, false).unwrap(); (c, w, wm) }).collect()).collect();
            let bad = std::sync::Mutex::new(vec![]);
            let gate = std::sync::Barrier::new(t as usize);
            std::thread::scope(|s| for cs in &cases {
                let (p, bad, gate) = (&p, &bad, &gate);
                s.spawn(move || { gate.wait(); for (j, (c, want, wm)) in cs.iter().enumerate() {
                    let mut m = c.mem.clone();
                    let got = run_b(c, p, &mut m, j % 2 == 1);
                    if let Some(d) = diff(c, want, wm, &got, &m, true) { bad.lock().unwrap().push(d); }
                } });
            });
            runs += t * n; oks += cases.iter().flatten().filter(|x| x.1.out == Out::Ok).count() as u64;
            let bad = bad.into_inner().unwrap();
            ndiff += bad.len() as u64;
            if !bad.is_empty() && ndiff < 40 { println!("DIFF round {r} program {k} x{}: {}", bad.len(), bad[0].chars().take(300).collect::<String>()); }
        }
        println!("THREADS {t} random {random}: {runs} runs, {oks} ok, {ndiff} differ, wraps {}, {:?}", WRAPS(), t0.elapsed());
        return;
    }
    if let Some(a) = get("--caches") { // arena bytes; many programs through the two batch caches, some replaced by another version
        let big = files.iter().map(|f| f.elf.text.len() / 8 + 2).max().unwrap_or(4000);
        let mut cs = Caches::new(a.parse().unwrap(), big * 2 + 64);
        let (mut runs, mut oks, mut bad) = (0u64, 0u64, 0u64);
        for seed in from..from + n {
            let k = (seed.wrapping_mul(0x9E3779B97F4A7C15) >> 40) as usize % files.len().max(1);
            let mut c = if files.is_empty() { let mut c = gen::case(seed / 3, ver).0; c.mem.truncate(4); if c.mem.len() < 4 { continue } c.mem[2] = Region::new(HEAP, &vec![0u8; 32768], true); if c.mem[3].va != INPUT { let d = c.mem[3].data().to_vec(); c.mem[3] = Region::new(INPUT, &d, true) } c } else { real::whole_of(seed, &files, Some(k)).unwrap() };
            if c.mem[3].len() > 128 * 1024 { continue; }
            if matches!(c.ver, 1 | 2) { continue; }
            c.regs = [0; 10]; c.regs[1] = INPUT;
            if c.ver == 0 { c.mem[1] = Region::new(STACK, &vec![0u8; 64 * 4096], true); }
            let id = (k % 7) as u8; // programs share an id: a new one under it is an upgrade
            let mut wm = c.mem.clone();
            let Ok(want) = reference(&c, &mut wm, c.ver == 0) else { continue };
            oks += (want.out == Out::Ok) as u64;
            if want.note.contains("stack frame") || want.note.contains("in stack region") { continue; }
            for fixed in [false, true] {
                runs += 1;
                match cs.run(&c, if files.is_empty() { (seed / 3 % 7) as u8 } else { id }, if files.is_empty() { seed / 3 } else { k as u64 }, fixed) {
                    Err(e) if e.contains("OutOfBounds") || e.contains("Invalid") || e.contains("Unsupp") => {} Err(e) => { bad += 1; println!("DIFF seed {seed} fixed {fixed}: {e}"); }
                    Ok((got, mut m)) => {
                        if c.ver == 0 { let s = m[1].data(); let mut v = Vec::with_capacity(64 * 4096); for f in 0..64 { v.extend_from_slice(&s[f * 8192..f * 8192 + 4096]); } m[1] = Region::new(STACK, &v, true); }
                        if let Some(d) = diff(&c, &want, &wm, &got, &m, false) { bad += 1; if bad < 20 { println!("DIFF seed {seed} program {k} fixed {fixed}: {}", d.chars().take(300).collect::<String>()); } }
                    }
                }
            }
        }
        println!("CACHES {runs} runs, {oks} ok, {bad} differ; replay {:?}\nfixed {:?}", cs.replay.stats, cs.fixed.stats);
        return;
    }
    let mut none = 0u64;
    let max: usize = get("--max").map_or(40, |x| x.parse().unwrap());
    std::panic::set_hook(Box::new(|_| {}));
    let mut st = Stat { ok: 0, fail: 0, refused: 0, comp: [0; 11] };
    let mut f = std::fs::OpenOptions::new().create(true).append(true).open(&out).unwrap();
    let mut seen: std::collections::HashMap<String, usize> = Default::default();
    let t0 = std::time::Instant::now();
    let mut lastf = std::fs::File::create(&last).unwrap();
    for seed in from..from + n {
        use std::io::Seek;
        lastf.seek(std::io::SeekFrom::Start(0)).unwrap();
        write!(lastf, "{seed:<20}").unwrap();
        let c = if files.is_empty() { { let c = gen::case(seed, ver).0; if a.iter().any(|x| x == "--stretch") { stretch(&c, seed) } else { c } } } else { match if whole { real::whole(seed, &files) } else { real::case(seed, &files) } { Some(c) => c, None => { none += 1; continue } } };
        let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { lean_svm_jit::sbpf_jit::NOFIT.store(0, std::sync::atomic::Ordering::Relaxed); let mut s2 = Stat { ok: 0, fail: 0, refused: 0, comp: [0; 11] }; let mut v = check(&c, only, &mut s2); if lean_svm_jit::sbpf_jit::NOFIT.load(std::sync::atomic::Ordering::Relaxed) > 0 { for x in v.iter_mut() { x.1 = format!("NOFIT {}", x.1) } } (v, s2) }));
        let all = match r {
            Ok((v, s2)) => { st.ok += s2.ok; st.fail += s2.fail; st.refused += s2.refused; for i in 0..11 { st.comp[i] += s2.comp[i] } v }
            Err(e) => vec![(0, format!("panic {}", e.downcast_ref::<String>().cloned().or(e.downcast_ref::<&str>().map(|s| s.to_string())).unwrap_or_default()))],
        };
        if all.is_empty() { continue; }
        let kind: String = all.iter().map(|(e, d)| format!("{}:{}", ENG[*e], d.chars().filter(|c| !c.is_ascii_digit()).take(28).collect::<String>())).collect::<Vec<_>>().join("|");
        let k = seen.entry(kind).or_default();
        *k += 1;
        if *k <= 3 && seen.len() <= max {
            let e = all[0].0;
            if whole { writeln!(f, "{} seed {seed} cu {} input ends {:02x?}\n{}", real::name(seed, &files), c.cu, { let d = c.mem[3].data(); let e = d.len() - 32; d[e.saturating_sub(48)..e].to_vec() }, both(&c, all[0].0)).unwrap(); for (e, d) in &all { writeln!(f, "  {}: {d}", ENG[*e]).unwrap(); } } else { writeln!(f, "{}", report(seed, &c, &all)).unwrap(); }
            if !all[0].1.starts_with("panic") && a.iter().any(|x| x == "--shrink") {
                let m = shrink(&c, e);
                let mut s3 = Stat { ok: 0, fail: 0, refused: 0, comp: [0; 11] };
                let d = check(&m, None, &mut s3);
                writeln!(f, "--- smaller\n{}", report(seed, &m, &d)).unwrap();
            }
        }
    }
    writeln!(f, "TOTAL from {from} n {n}: ok {} fail {} refused {} compile-refusals {:?} none {none} in {:?}", st.ok, st.fail, st.refused, st.comp, t0.elapsed()).unwrap();
    writeln!(f, "WRAPS {}", lean_svm_jit::sbpf_jit::WRAPS.load(std::sync::atomic::Ordering::Relaxed)).unwrap();
    for (k, v) in &seen { writeln!(f, "KIND {v:6} {k}").unwrap(); }
}
