mod engines;
mod gen;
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

const ENG: [&str; 7] = ["sbpf-eager", "sbpf-lazy", "sbpf-eager-cow", "sbpf-lazy-cow", "sbpf-lazy-tagged", "opt-eager", "opt-lazy"];
struct Stat { ok: u64, fail: u64, refused: u64, comp: [u64; 7] }

/// Returns (engine, difference) pairs.
fn check(c: &Case, only: Option<usize>, st: &mut Stat) -> Vec<(usize, String)> {
    let mut out = vec![];
    let mut wm = c.mem.clone();
    let want = match reference(c, &mut wm, false) { Ok(w) => w, Err(_) => { st.refused += 1; return out } };
    if want.out == Out::Ok { st.ok += 1 } else { st.fail += 1 }
    for e in 0..7 {
        if only.is_some_and(|o| o != e) { continue; }
        let mut m = c.mem.clone();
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
    let mut st = Stat { ok: 0, fail: 0, refused: 0, comp: [0; 7] };
    let first = check(c, Some(e), &mut st);
    let Some(f) = first.first().map(|x| class(&x.1)) else { return c.clone() };
    let mut same = |c: &Case| check(c, Some(e), &mut st).iter().any(|x| class(&x.1) == f);
    let mut c = c.clone();
    for _ in 0..4 {
        let n = c.text.len() / 8;
        let mut changed = false;
        for len in [32, 16, 8, 4, 2, 1] {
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

fn report(seed: u64, c: &Case, all: &[(usize, String)]) -> String {
    let mut s = format!("=== seed {seed} v{} cu {} entry {} regs {:x?}\n", c.ver, c.cu, c.entry, c.regs);
    for r in &c.mem { s += &format!("  region {:#x} len {} w {}\n", r.va, r.len(), r.w); }
    for (e, d) in all { s += &format!("  {}: {d}\n", ENG[*e]); }
    s + &dis(c)
}

fn main() {
    let a: Vec<String> = std::env::args().collect();
    let get = |k: &str| a.iter().position(|x| x == k).and_then(|i| a.get(i + 1)).cloned();
    let (from, n): (u64, u64) = (get("--from").map_or(0, |x| x.parse().unwrap()), get("--n").map_or(1000, |x| x.parse().unwrap()));
    let ver = get("--ver").map(|x| x.parse().unwrap());
    let only = get("--eng").map(|x| x.parse().unwrap());
    let (out, last) = (get("--out").unwrap_or("out.txt".into()), get("--last").unwrap_or("last.txt".into()));
    let max: usize = get("--max").map_or(40, |x| x.parse().unwrap());
    std::panic::set_hook(Box::new(|_| {}));
    let mut st = Stat { ok: 0, fail: 0, refused: 0, comp: [0; 7] };
    let mut f = std::fs::OpenOptions::new().create(true).append(true).open(&out).unwrap();
    let mut seen: std::collections::HashMap<String, usize> = Default::default();
    let t0 = std::time::Instant::now();
    let mut lastf = std::fs::File::create(&last).unwrap();
    for seed in from..from + n {
        use std::io::Seek;
        lastf.seek(std::io::SeekFrom::Start(0)).unwrap();
        write!(lastf, "{seed:<20}").unwrap();
        let (c, _) = gen::case(seed, ver);
        let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { let mut s2 = Stat { ok: 0, fail: 0, refused: 0, comp: [0; 7] }; let v = check(&c, only, &mut s2); (v, s2) }));
        let all = match r {
            Ok((v, s2)) => { st.ok += s2.ok; st.fail += s2.fail; st.refused += s2.refused; for i in 0..7 { st.comp[i] += s2.comp[i] } v }
            Err(e) => vec![(0, format!("panic {}", e.downcast_ref::<String>().cloned().or(e.downcast_ref::<&str>().map(|s| s.to_string())).unwrap_or_default()))],
        };
        if all.is_empty() { continue; }
        let kind: String = all.iter().map(|(e, d)| format!("{}:{}", ENG[*e], d.chars().filter(|c| !c.is_ascii_digit()).take(28).collect::<String>())).collect::<Vec<_>>().join("|");
        let k = seen.entry(kind).or_default();
        *k += 1;
        if *k <= 3 && seen.len() <= max {
            let e = all[0].0;
            writeln!(f, "{}", report(seed, &c, &all)).unwrap();
            if !all[0].1.starts_with("panic") && a.iter().any(|x| x == "--shrink") {
                let m = shrink(&c, e);
                let mut s3 = Stat { ok: 0, fail: 0, refused: 0, comp: [0; 7] };
                let d = check(&m, None, &mut s3);
                writeln!(f, "--- smaller\n{}", report(seed, &m, &d)).unwrap();
            }
        }
    }
    writeln!(f, "TOTAL from {from} n {n}: ok {} fail {} refused {} compile-refusals {:?} in {:?}", st.ok, st.fail, st.refused, st.comp, t0.elapsed()).unwrap();
    for (k, v) in &seen { writeln!(f, "KIND {v:6} {k}").unwrap(); }
}
