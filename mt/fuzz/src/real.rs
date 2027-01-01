//! Functions cut out of real programs, with all they call, on memory full of plausible values.
use crate::engines::*;
use crate::gen::Rng;
use lean_svm_jit::sbpf::{parse_elf, LoadedElf, Version};

pub struct File { name: String, pub elf: LoadedElf, ver: u8, fns: Vec<usize> }

pub fn load(dir: &str) -> Vec<File> {
    let mut out = vec![];
    let mut names: Vec<_> = std::fs::read_dir(dir).unwrap().flatten().map(|e| e.path()).collect();
    names.sort();
    for p in names {
        let bytes = std::fs::read(&p).unwrap();
        let Ok(elf) = parse_elf(&bytes) else { eprintln!("cannot load {}", p.display()); continue };
        let ver = match elf.version { Version::V0 => 0, Version::V1 => 1, Version::V2 => 2, Version::V3 => 3, Version::V4 => 4 };
        let n = elf.text.len() / 8;
        let (mut fns, mut pc) = (vec![elf.entry_pc], 0);
        while pc < n {
            let b = &elf.text[pc * 8..pc * 8 + 8];
            if b[0] == 0x18 { pc += 2; continue; }
            if b[0] == 0x85 && b[1] >> 4 == 1 { fns.push((pc as i64 + 1 + i32::from_le_bytes(b[4..8].try_into().unwrap()) as i64) as usize); }
            pc += 1;
        }
        fns.sort();
        fns.dedup();
        out.push(File { name: p.display().to_string(), elf, ver, fns });
    }
    for f in &out { eprintln!("{} v{} functions {}", f.name, f.ver, f.fns.len()); }
    out
}

/// Everything that can be reached from `start`, packed together. `None` if it is too long.
fn closure(f: &File, start: usize, max: usize) -> Option<(Vec<u8>, usize)> {
    let t = &f.elf.text;
    let n = t.len() / 8;
    let mut seen = std::collections::BTreeSet::new();
    let mut todo = vec![start];
    while let Some(mut pc) = todo.pop() {
        while pc < n && seen.insert(pc) {
            if seen.len() > max { return None; }
            let b = &t[pc * 8..pc * 8 + 8];
            let to = (pc as i64 + 1 + i16::from_le_bytes([b[2], b[3]]) as i64) as usize;
            match b[0] {
                0x18 if f.ver != 2 => { seen.insert(pc + 1); pc += 2; continue; }
                0x95 => break,
                0x05 => { pc = to; continue; }
                0x85 => if b[1] >> 4 == 1 { todo.push((pc as i64 + 1 + i32::from_le_bytes(b[4..8].try_into().unwrap()) as i64) as usize) },
                0x8d => {}
                o if o & 7 == 5 || (o & 7 == 6 && f.ver >= 3) => todo.push(to),
                _ => {}
            }
            pc += 1;
        }
    }
    let at: Vec<usize> = seen.iter().copied().collect();
    let new = |pc: usize| at.binary_search(&pc).ok().map(|x| x as i64);
    let mut out = Vec::with_capacity(at.len() * 8);
    let mut hi = false;
    for (i, &pc) in at.iter().enumerate() {
        let mut b: [u8; 8] = t[pc * 8..pc * 8 + 8].try_into().unwrap();
        if !hi {
            let cls = b[0] & 7;
            if b[0] == 0x85 && b[1] >> 4 == 1 {
                let to = (pc as i64 + 1 + i32::from_le_bytes(b[4..8].try_into().unwrap()) as i64) as usize;
                b[4..8].copy_from_slice(&((new(to)? - i as i64 - 1) as i32).to_le_bytes());
            } else if (cls == 5 || (cls == 6 && f.ver >= 3)) && !matches!(b[0], 0x85 | 0x8d | 0x95) {
                let to = (pc as i64 + 1 + i16::from_le_bytes([b[2], b[3]]) as i64) as usize;
                b[2..4].copy_from_slice(&i16::try_from(new(to)? - i as i64 - 1).ok()?.to_le_bytes());
            }
        }
        hi = !hi && b[0] == 0x18 && f.ver != 2;
        out.extend(b);
    }
    Some((out, new(start)? as usize))
}

pub fn case(seed: u64, files: &[File]) -> Option<Case> {
    let mut r = Rng(seed.wrapping_mul(0x9E3779B97F4A7C15) ^ 0x55AA);
    let f = &files[r.n(files.len())];
    let start = f.fns[r.n(f.fns.len())];
    let max = r.of(&[60usize, 300, 1000, 4000]);
    let (text, entry) = closure(f, start, max)?;
    let in_len = 2048 + 8 * r.n(1024);
    let style = r.n(5);
    let value = |r: &mut Rng| -> u64 {
        match r.n(12) {
            0..=3 => INPUT + (8 * r.n(in_len / 8)) as u64,
            4 => HEAP + (8 * r.n(1024)) as u64,
            5 if !f.elf.rodata.is_empty() => f.elf.rodata_vaddr + r.n(f.elf.rodata.len()) as u64,
            6 => r.next(),
            7 => 0,
            8 => r.n(3) as u64,
            _ => r.n(64) as u64,
        }
    };
    let fill = |r: &mut Rng, n: usize| -> Vec<u8> {
        let mut v = Vec::with_capacity(n + 8);
        while v.len() < n {
            match style {
                0 => v.extend([0u8; 8]),
                1 => v.extend((r.n(4) as u64).to_le_bytes()),
                2 if r.p(50) => v.extend((r.next() & 0x0301_0001_0200_0101).to_le_bytes()),
                _ => v.extend(value(r).to_le_bytes()),
            }
        }
        v.truncate(n);
        v
    };
    let (input, mut heap) = (fill(&mut r, in_len), fill(&mut r, 32768));
    heap[..8].copy_from_slice(&if r.p(50) { 0u64 } else { HEAP + 30000 }.to_le_bytes());
    let mut regs = [0u64; 10];
    for i in 1..6 { regs[i] = if r.p(70) { [INPUT + (8 * r.n(64)) as u64, INPUT + 1024 + (8 * r.n(64)) as u64, STACK + 512, HEAP + 4096, HEAP + 8192][r.n(5)] } else { value(&mut r) }; }
    regs[0] = r.next();
    for i in 6..10 { regs[i] = r.n(99) as u64; }
    let cu = match r.n(8) { 0 => 1 + r.n(100) as u64, 1 => 1 + r.n(1000) as u64, _ => 30_000 };
    let mem = vec![
        Region::new(f.elf.rodata_vaddr, if f.elf.rodata.is_empty() { &[0u8; 8] } else { &f.elf.rodata }, false),
        Region::new(STACK, &vec![0u8; 64 * 4096], true),
        Region::new(HEAP, &heap, true),
        Region::new(INPUT, &input, true),
    ];
    Some(Case { ver: f.ver, text, entry, regs, cu, mem })
}

/// A whole program from its own entry point, on an input with accounts as the loader lays it out.
pub fn whole(seed: u64, files: &[File]) -> Option<Case> { whole_of(seed, files, None) }
pub fn whole_of(seed: u64, files: &[File], which: Option<usize>) -> Option<Case> {
    let mut r = Rng(seed.wrapping_mul(0x9E3779B97F4A7C15) ^ 0x77BB);
    let k = r.n(files.len());
    let f = &files[which.unwrap_or(k)];
    let mut v: Vec<u8> = vec![];
    let na = r.of(&[0usize, 1, 2, 3, 4, 6]);
    v.extend((na as u64).to_le_bytes());
    let keys: Vec<Vec<u8>> = (0..4).map(|_| (0..32).map(|_| r.next() as u8).collect()).collect();
    for i in 0..na {
        if i > 0 && r.p(8) { v.extend([r.n(i) as u8, 0, 0, 0, 0, 0, 0, 0]); continue; }
        v.extend([0xff, r.p(70) as u8, r.p(80) as u8, r.p(5) as u8, 0, 0, 0, 0]);
        v.extend(if r.p(25) { &keys[3] } else if r.p(15) { &keys[0] } else { &keys[1] });
        v.extend(if r.p(70) { &keys[3] } else if r.p(50) { &keys[2] } else { &keys[0] });
        v.extend((r.n(1 << 40) as u64).to_le_bytes());
        let n = r.of(&[0usize, 8, 40, 82, 165, 200, 355, 1000]);
        v.extend((n as u64).to_le_bytes());
        let style = r.n(4);
        for _ in 0..n { v.push(match style { 0 => 0, 1 => r.n(2) as u8, 2 => if r.p(80) { 0 } else { r.next() as u8 }, _ => r.next() as u8 }); }
        v.extend(vec![0u8; 10240 + (8 - n % 8) % 8]);
        v.extend(u64::MAX.to_le_bytes());
    }
    let n = r.of(&[0usize, 1, 4, 8, 9, 12, 33, 40, 66, 200]);
    v.extend((n as u64).to_le_bytes());
    for i in 0..n { v.push(if i == 0 { r.n(40) as u8 } else if r.p(60) { 0 } else { r.next() as u8 }); }
    v.extend(&keys[3]);
    let mut regs = [0u64; 10];
    regs[1] = INPUT;
    let cu = match r.n(6) { 0 => 1 + r.n(3000) as u64, _ => 200_000 };
    let mem = vec![
        Region::new(f.elf.rodata_vaddr, if f.elf.rodata.is_empty() { &[0u8; 8] } else { &f.elf.rodata }, false),
        Region::new(STACK, &vec![0u8; 64 * 4096], true),
        Region::new(HEAP, &vec![0u8; 32768], true),
        Region::new(INPUT, &v, true),
    ];
    Some(Case { ver: f.ver, text: f.elf.text.clone(), entry: f.elf.entry_pc, regs, cu, mem })
}
pub fn name(seed: u64, files: &[File]) -> String { let mut r = Rng(seed.wrapping_mul(0x9E3779B97F4A7C15) ^ 0x77BB); files[r.n(files.len())].name.clone() }

/// Every function of a real program, called from a two-instruction stub put behind the program's own code.
pub fn each(files: &[File], k: u64, mut go: impl FnMut(&str, usize, &Case)) {
    for f in files {
        for &at in &f.fns {
            for i in 0..k {
                let mut r = Rng((at as u64 * 1000 + i).wrapping_mul(0x9E3779B97F4A7C15) ^ 0x1234);
                let mut text = f.elf.text.clone();
                let n = text.len() / 8;
                text.extend([0x85, 0x10, 0, 0]);
                text.extend((at as i32 - n as i32 - 1).to_le_bytes());
                text.extend([0xbf, 0xa1, 0, 0, 0, 0, 0, 0]); // r1 = r10
                text.extend([0x7b, 0x1a, 0xf8, 0xff, 0, 0, 0, 0]); // [r10 - 8] = r1
                text.extend([0x95, 0, 0, 0, 0, 0, 0, 0]);
                let style = r.n(4);
                let mut word = |r: &mut Rng| -> u64 { match style { 0 => 0, 1 => r.n(4) as u64, _ => match r.n(8) { 0..=3 => INPUT + 8 * r.n(1000) as u64, 4 => HEAP + 8 * r.n(1000) as u64, 5 => r.next(), _ => r.n(40) as u64 } } };
                let input: Vec<u8> = (0..1024).flat_map(|_| word(&mut r).to_le_bytes()).collect();
                let heap: Vec<u8> = (0..4096).flat_map(|j| if j == 0 { 0u64 } else { word(&mut r) }.to_le_bytes()).collect();
                let mut regs = [0u64; 10];
                for j in 1..6 { regs[j] = match r.n(6) { 0 => r.n(300) as u64, 1 => HEAP + 1024, 2 => STACK + 2048, _ => INPUT + 8 * r.n(200) as u64 }; }
                let mem = vec![
                    Region::new(f.elf.rodata_vaddr, if f.elf.rodata.is_empty() { &[0u8; 8] } else { &f.elf.rodata }, false),
                    Region::new(STACK, &vec![0u8; 64 * 4096], true),
                    Region::new(HEAP, &heap, true),
                    Region::new(INPUT, &input, true),
                ];
                go(&f.name, at, &Case { ver: f.ver, text, entry: n, regs, cu: 30_000, mem });
            }
        }
    }
}

/// One program, one writable account with these words as its data.
pub fn one(f: &File, words: &[u64]) -> Case {
    let mut v: Vec<u8> = vec![1, 0, 0, 0, 0, 0, 0, 0, 0xff, 1, 1, 0, 0, 0, 0, 0];
    v.extend([3u8; 32]);
    v.extend([9u8; 32]);
    v.extend(5_000_000u64.to_le_bytes());
    v.extend((words.len() as u64 * 8).to_le_bytes());
    for w in words { v.extend(w.to_le_bytes()); }
    v.extend(vec![0u8; 10240]);
    v.extend(u64::MAX.to_le_bytes());
    v.extend(0u64.to_le_bytes());
    v.extend([9u8; 32]);
    let mut regs = [0u64; 10];
    regs[1] = INPUT;
    let mem = vec![Region::new(f.elf.rodata_vaddr, if f.elf.rodata.is_empty() { &[0u8; 8] } else { &f.elf.rodata }, false), Region::new(STACK, &vec![0u8; 64 * 4096], true), Region::new(HEAP, &vec![0u8; 32768], true), Region::new(INPUT, &v, true)];
    Case { ver: f.ver, text: f.elf.text.clone(), entry: f.elf.entry_pc, regs, cu: 200_000, mem }
}
