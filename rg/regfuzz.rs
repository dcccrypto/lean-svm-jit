// Random straight-line code, loops and calls over the data of two accounts, close to the ends of their regions.
use lean_svm_jit::{JitMode, LiteSVM as Jit};
use litesvm::LiteSVM as Ref;
use solana_account::Account;
use solana_address::Address;
use solana_instruction::{account_meta::AccountMeta, Instruction};
use solana_keypair::Keypair;
use solana_message::{Message, VersionedMessage};
use solana_signer::Signer;
use solana_transaction::versioned::VersionedTransaction;
use std::collections::BTreeMap;
#[inline]
fn insn(opc: u8, dst: u8, src: u8, off: i16, imm: i32) -> [u8; 8] {
    let mut b = [0u8; 8];
    b[0] = opc;
    b[1] = (dst & 0x0F) | ((src & 0x0F) << 4);
    b[2..4].copy_from_slice(&off.to_le_bytes());
    b[4..8].copy_from_slice(&imm.to_le_bytes());
    b
}

/// Build a valid strict sBPF v3 ELF64 `.so` (SIMD-0189).
fn build_sbpf_v3_elf(text: &[u8], rodata: &[u8]) -> Vec<u8> {
    assert_eq!(text.len() % 8, 0);
    let has_rodata = !rodata.is_empty();
    let phnum: u16 = if has_rodata { 2 } else { 1 };
    let ehdr_size = 64usize;
    let phdr_size = 56usize;
    let hdr_end = ehdr_size + (phnum as usize) * phdr_size;
    let rodata_padded_len = if has_rodata { (rodata.len() + 7) & !7 } else { 0 };
    let rodata_off = hdr_end;
    let text_off = if has_rodata { rodata_off + rodata_padded_len } else { hdr_end };

    let total_size = text_off + text.len();
    let mut elf = vec![0u8; total_size];

    elf[0..4].copy_from_slice(b"\x7fELF");
    elf[4] = 2;
    elf[5] = 1;
    elf[6] = 1;
    elf[16..18].copy_from_slice(&3u16.to_le_bytes());
    elf[18..20].copy_from_slice(&247u16.to_le_bytes());
    elf[20..24].copy_from_slice(&1u32.to_le_bytes());
    elf[24..32].copy_from_slice(&0x1_0000_0000u64.to_le_bytes());
    elf[32..40].copy_from_slice(&(ehdr_size as u64).to_le_bytes());
    elf[48..52].copy_from_slice(&3u32.to_le_bytes()); // SBPFv3
    elf[52..54].copy_from_slice(&64u16.to_le_bytes());
    elf[54..56].copy_from_slice(&56u16.to_le_bytes());
    elf[56..58].copy_from_slice(&phnum.to_le_bytes());

    let write_phdr = |elf: &mut [u8], idx: usize, flags: u32, off: usize, vaddr: u64, sz: usize| {
        let p = ehdr_size + idx * phdr_size;
        elf[p..p + 4].copy_from_slice(&1u32.to_le_bytes());
        elf[p + 4..p + 8].copy_from_slice(&flags.to_le_bytes());
        elf[p + 8..p + 16].copy_from_slice(&(off as u64).to_le_bytes());
        elf[p + 16..p + 24].copy_from_slice(&vaddr.to_le_bytes());
        elf[p + 24..p + 32].copy_from_slice(&vaddr.to_le_bytes());
        elf[p + 32..p + 40].copy_from_slice(&(sz as u64).to_le_bytes());
        elf[p + 40..p + 48].copy_from_slice(&(sz as u64).to_le_bytes());
        elf[p + 48..p + 56].copy_from_slice(&8u64.to_le_bytes());
    };

    if has_rodata {
        write_phdr(&mut elf, 0, 4, rodata_off, 0, rodata_padded_len);
        write_phdr(&mut elf, 1, 1, text_off, 0x1_0000_0000, text.len());
        elf[rodata_off..rodata_off + rodata.len()].copy_from_slice(rodata);
    } else {
        write_phdr(&mut elf, 0, 1, text_off, 0x1_0000_0000, text.len());
    }
    elf[text_off..text_off + text.len()].copy_from_slice(text);
    elf
}

/// Build a valid sBPF v0 ELF64 `.so` with section headers (`.text`, optional `.rodata`, `.shstrtab`).
fn build_sbpf_v0_elf(text: &[u8], rodata: &[u8]) -> Vec<u8> {
    assert_eq!(text.len() % 8, 0);
    let shstrtab: &[u8] = b"\0.text\0.rodata\0.shstrtab\0";
    let ehdr_size = 64usize;
    let text_off = 0x120usize;
    let rodata_off = (text_off + text.len() + 7) & !7;
    let rodata_len = rodata.len();
    let shstr_off = (rodata_off + rodata_len + 7) & !7;
    let shoff = (shstr_off + shstrtab.len() + 7) & !7;
    let shnum: u16 = if rodata_len > 0 { 4 } else { 3 };
    let total_size = shoff + (shnum as usize) * 64;
    let mut elf = vec![0u8; total_size];

    // ELF64 header (e_flags = 0 -> SBPFv0)
    elf[0..4].copy_from_slice(b"\x7fELF");
    elf[4] = 2;
    elf[5] = 1;
    elf[6] = 1;
    elf[16..18].copy_from_slice(&3u16.to_le_bytes()); // ET_DYN
    elf[18..20].copy_from_slice(&247u16.to_le_bytes()); // EM_BPF
    elf[20..24].copy_from_slice(&1u32.to_le_bytes());
    elf[24..32].copy_from_slice(&(text_off as u64).to_le_bytes()); // e_entry
    elf[32..40].copy_from_slice(&(ehdr_size as u64).to_le_bytes()); // e_phoff
    elf[40..48].copy_from_slice(&(shoff as u64).to_le_bytes()); // e_shoff
    elf[48..52].copy_from_slice(&0u32.to_le_bytes()); // e_flags = SBPFv0
    elf[52..54].copy_from_slice(&64u16.to_le_bytes());
    elf[54..56].copy_from_slice(&56u16.to_le_bytes());
    elf[56..58].copy_from_slice(&1u16.to_le_bytes()); // e_phnum = 1
    elf[58..60].copy_from_slice(&64u16.to_le_bytes()); // e_shentsize
    elf[60..62].copy_from_slice(&shnum.to_le_bytes());
    elf[62..64].copy_from_slice(&(shnum - 1).to_le_bytes()); // e_shstrndx

    // PT_LOAD covering [text_off .. rodata_off + rodata_len]
    let load_sz = (rodata_off + rodata_len) - text_off;
    let p = ehdr_size;
    elf[p..p + 4].copy_from_slice(&1u32.to_le_bytes()); // PT_LOAD
    elf[p + 4..p + 8].copy_from_slice(&5u32.to_le_bytes()); // PF_R | PF_X
    elf[p + 8..p + 16].copy_from_slice(&(text_off as u64).to_le_bytes());
    elf[p + 16..p + 24].copy_from_slice(&(text_off as u64).to_le_bytes());
    elf[p + 24..p + 32].copy_from_slice(&(text_off as u64).to_le_bytes());
    elf[p + 32..p + 40].copy_from_slice(&(load_sz as u64).to_le_bytes());
    elf[p + 40..p + 48].copy_from_slice(&(load_sz as u64).to_le_bytes());
    elf[p + 48..p + 56].copy_from_slice(&8u64.to_le_bytes());

    elf[text_off..text_off + text.len()].copy_from_slice(text);
    if rodata_len > 0 {
        elf[rodata_off..rodata_off + rodata_len].copy_from_slice(rodata);
    }
    elf[shstr_off..shstr_off + shstrtab.len()].copy_from_slice(shstrtab);

    let write_shdr = |elf: &mut [u8], idx: usize, name: u32, ty: u32, flags: u64, addr: u64, off: u64, sz: u64| {
        let s = shoff + idx * 64;
        elf[s..s + 4].copy_from_slice(&name.to_le_bytes());
        elf[s + 4..s + 8].copy_from_slice(&ty.to_le_bytes());
        elf[s + 8..s + 16].copy_from_slice(&flags.to_le_bytes());
        elf[s + 16..s + 24].copy_from_slice(&addr.to_le_bytes());
        elf[s + 24..s + 32].copy_from_slice(&off.to_le_bytes());
        elf[s + 32..s + 40].copy_from_slice(&sz.to_le_bytes());
        elf[s + 48..s + 56].copy_from_slice(&8u64.to_le_bytes());
    };
    // Section 1: .text (SHF_ALLOC | SHF_EXECINSTR = 6)
    write_shdr(&mut elf, 1, 1, 1, 6, text_off as u64, text_off as u64, text.len() as u64);
    if rodata_len > 0 {
        // Section 2: .rodata (SHF_ALLOC = 2)
        write_shdr(&mut elf, 2, 7, 1, 2, rodata_off as u64, rodata_off as u64, rodata_len as u64);
        // Section 3: .shstrtab (SHT_STRTAB = 3)
        write_shdr(&mut elf, 3, 15, 3, 0, 0, shstr_off as u64, shstrtab.len() as u64);
    } else {
        // Section 2: .shstrtab (SHT_STRTAB = 3)
        write_shdr(&mut elf, 2, 15, 3, 0, 0, shstr_off as u64, shstrtab.len() as u64);
    }
    elf
}


struct Rng(u64);
impl Rng {
    fn n(&mut self) -> u64 { self.0 ^= self.0 << 13; self.0 ^= self.0 >> 7; self.0 ^= self.0 << 17; self.0.wrapping_mul(0x2545F4914F6CDD1D) >> 11 }
    fn to(&mut self, k: u64) -> u64 { self.n() % k.max(1) }
    fn p(&mut self, pct: u64) -> bool { self.to(100) < pct }
}
#[derive(Clone, Debug)]
struct Case { v3: bool, lens: [usize; 2], own1: bool, ro1: bool, text: Vec<[u8; 8]>, fixed: usize }
#[derive(Clone, Debug, PartialEq)]
struct Out { ok: bool, err: String, cu: u64, accts: Vec<(u64, Vec<u8>)> }

macro_rules! run { ($svm:expr, $c:expr) => {{
    let mut svm = $svm; let c: &Case = $c;
    let prog = Address::new_from_array([0xA1; 32]);
    let payer = Keypair::new_from_array([9; 32]);
    svm.airdrop(&payer.pubkey(), 1_000_000_000_000).unwrap();
    let text = c.text.concat();
    svm.add_program(prog, &if c.v3 { build_sbpf_v3_elf(&text, &[]) } else { build_sbpf_v0_elf(&text, &[]) }).expect("load");
    let keys = [Address::new_from_array([1; 32]), Address::new_from_array([2; 32])];
    for i in 0..2 {
        let data: Vec<u8> = (0..c.lens[i]).map(|j| (j * 7 + i * 31 + 1) as u8 | 1).collect();
        svm.set_account(keys[i], Account { lamports: 100_000_000_000, data, owner: if i == 0 || c.own1 { prog } else { Address::new_from_array([7; 32]) }, executable: false, rent_epoch: u64::MAX }).unwrap();
    }
    let ix = Instruction { program_id: prog, accounts: vec![AccountMeta::new(keys[0], false), if c.ro1 { AccountMeta::new_readonly(keys[1], false) } else { AccountMeta::new(keys[1], false) }], data: vec![1, 2, 3] };
    let msg = Message::new_with_blockhash(&[ix], Some(&payer.pubkey()), &svm.latest_blockhash());
    let tx = VersionedTransaction::try_new(VersionedMessage::Legacy(msg), &[&payer]).unwrap();
    let (ok, err, m) = match svm.send_transaction(tx) { Ok(m) => (true, String::new(), m), Err(e) => (false, format!("{:?}", e.err), e.meta) };
    Out { ok, err, cu: m.compute_units_consumed, accts: keys.iter().map(|k| svm.get_account(k).map(|x| (x.lamports, x.data.to_vec())).unwrap_or_default()).collect() }
}}}

fn gen(r: &mut Rng) -> Case {
    let pick = [0usize, 1, 3, 7, 8, 9, 16, 24, 31, 40, 64, 100];
    let lens = [pick[r.to(12) as usize], pick[r.to(12) as usize]];
    let (own1, ro1) = (r.p(40), r.p(40));
    let d0 = 96i64; let d1 = ((d0 + lens[0] as i64 + 10240 + 7) & !7) + 8 + 88;
    let mut t: Vec<[u8; 8]> = vec![
        insn(0xbf, 6, 1, 0, 0), insn(0xbf, 7, 1, 0, 0), insn(0x07, 7, 0, 0, d1 as i32), insn(0xb7, 8, 0, 0, 7), insn(0xbf, 9, 1, 0, 0), insn(0x07, 9, 0, 0, d0 as i32),
        insn(0xb7, 0, 0, 0, 0), insn(0xb7, 2, 0, 0, 3), insn(0xb7, 3, 0, 0, 5), insn(0xb7, 4, 0, 0, 9), insn(0xb7, 5, 0, 0, 11),
    ];
    let fixed = t.len();
    let v3 = r.p(40);
    let edge = r.p(50);
    let mut delta = [0i64; 10]; // what was added to r7 and r9
    let base_of = |b: usize| -> i64 { match b { 7 => d1, 9 => d0, _ => 0 } };
    let sizes = [(8, 0x79u8, 0x7bu8, 0x7au8), (4, 0x61, 0x63, 0x62), (2, 0x69, 0x6b, 0x6a), (1, 0x71, 0x73, 0x72)];
    let n = 4 + r.to(40);
    let mut skips: Vec<usize> = vec![]; // open forward jumps
    let mut i = 0;
    while i < n {
        i += 1;
        // a run of accesses next to each other, as a compiler writes them
        let b = [6usize, 7, 9, 7, 9][r.to(5) as usize];
        let a1 = if b == 7 { true } else if b == 9 { false } else { r.p(50) };
        let (start, len) = if a1 { (d1, lens[1] as i64) } else { (d0, lens[0] as i64) };
        match r.to(20) {
            0..=12 => {
                let (w, ld, sx, si) = sizes[r.to(4) as usize];
                let k = 1 + r.to(4) as i64;
                let store = r.p(45) && !(a1 && !(own1 && !ro1) && !r.p(3));
                let span = w * k;
                let at = if edge && r.p(25) { start + [len - span, len - span + 1, len - w, len, -8, -w, -16, len + 8, len + 10240 - span, len + 10240 - span + 1][r.to(10) as usize] }
                    else if len >= span { start + r.to((len - span + 1) as u64) as i64 } else if store && !a1 && r.p(50) { start + r.to(40) as i64 } else { start - 88 + 8 * r.to(9) as i64 - 0 };
                if store && at < start && at + span > start - 88 { continue } // not the header
                let mut order: Vec<i64> = (0..k).collect();
                if r.p(30) { order.reverse() }
                for o in order {
                    let off = at + o * w - base_of(b) - delta[b];
                    if off < -32768 || off > 32767 { continue }
                    if store { let s = [2u8, 3, 4, 5, 8][r.to(5) as usize]; t.push(if r.p(25) { insn(si, b as u8, 0, off as i16, r.n() as i32) } else { insn(sx, b as u8, s, off as i16, 0) }); }
                    else { let d = 2 + r.to(4) as u8; t.push(insn(ld, d, b as u8, off as i16, 0)); if r.p(60) { t.push(insn(0xaf, 8, d, 0, 0)); t.push(insn(0x27, 8, 0, 0, 0x01000193)); } }
                }
            }
            13 => { let b = [7usize, 9][r.to(2) as usize]; let k = r.to(40) as i64 - 20; if skips.is_empty() { t.push(insn(0x07, b as u8, 0, 0, k as i32)); delta[b] += k; } }
            14 => t.push(insn(0x0f, 8, 2 + r.to(4) as u8, 0, 0)),
            15 => { let cond = [0x15u8, 0x55, 0x25, 0xa5][r.to(4) as usize]; skips.push(t.len()); t.push(insn(cond, 2 + r.to(4) as u8, 0, 0, r.to(4) as i32)); }
            16 => if let Some(at) = skips.pop() { let off = (t.len() - at - 1) as i16; t[at][2..4].copy_from_slice(&off.to_le_bytes()); },
            17 => { // the header's length of account 0
                let v = if r.p(60) { lens[0] as i64 + r.to(64) as i64 } else { r.to(lens[0] as u64 + 1) as i64 };
                t.push(insn(0x7a, 6, 0, 88, v as i32)); }
            18 => { // a loop over bytes or words of an account
                if len < 8 || !skips.is_empty() { continue }
                let (w, ld, sx, _) = sizes[r.to(4) as usize];
                let more = if edge && r.p(10) { 2 } else { 0 }; let cnt = 1 + r.to((len / w) as u64 + more) as i64;
                let store = r.p(40) && (!a1 || (own1 && !ro1));
                let sb = if a1 { 7u8 } else { 9 };
                t.push(insn(0xbf, 2, sb, 0, 0)); t.push(insn(0x07, 2, 0, 0, -(delta[sb as usize]) as i32));
                t.push(insn(0xb7, 3, 0, 0, 0));
                let top = t.len();
                if store { t.push(insn(sx, 2, 8, 0, 0)); } else { t.push(insn(ld, 4, 2, 0, 0)); t.push(insn(0xaf, 8, 4, 0, 0)); }
                t.push(insn(0x07, 2, 0, 0, w as i32)); t.push(insn(0x07, 3, 0, 0, 1));
                let off = top as i64 - t.len() as i64 - 1;
                t.push(insn(0xa5, 3, 0, off as i16, cnt as i32));
            }
            _ => { t.push(insn(0x7b, 10, 8, -8 * (1 + r.to(8) as i16), 0)); }
        }
    }
    while let Some(at) = skips.pop() { let off = (t.len() - at - 1) as i16; t[at][2..4].copy_from_slice(&off.to_le_bytes()); }
    if lens[0] >= 8 { t.push(insn(0x7b, 6, 8, 96, 0)); }
    t.push(insn(0xb7, 0, 0, 0, 0)); t.push(insn(0x95, 0, 0, 0, 0));
    Case { v3, lens, own1, ro1, text: t, fixed }
}
fn same_err(x: &str, y: &str) -> bool {
    let t = x.trim_start_matches("InstructionError(0, ").trim_end_matches(')');
    y.contains(t) || (t == "ProgramFailedToComplete" && !y.contains("Builtin") && !y.contains("Data") && !y.contains("Runtime"))
}
fn diff(c: &Case, mode: JitMode) -> Option<(String, Out, Out)> {
    let x = run!(Ref::new(), c); let y = run!(Jit::new().with_jit_mode(mode), c);
    let k = if x.ok != y.ok { format!("RESULT litesvm {} here {}", if x.ok { "ok" } else { &x.err }, if y.ok { "ok" } else { &y.err }) }
        else if x.accts != y.accts { "ACCOUNTS".into() } else if x.cu != y.cu { format!("CU ({} / {})", x.err, y.err) }
        else if !x.ok && !same_err(&x.err, &y.err) { format!("ERROR {} / {}", x.err, y.err) } else { return None };
    Some((k, x, y))
}
fn main() {
    let v: Vec<String> = std::env::args().collect();
    let (from, n): (u64, u64) = (v[1].parse().unwrap(), v[2].parse().unwrap());
    let mut kinds: BTreeMap<String, (u64, u64)> = BTreeMap::new(); let mut errs: BTreeMap<String, u64> = BTreeMap::new();
    for s in from..from + n {
        let mut c = gen(&mut Rng(s.wrapping_mul(0x9E3779B97F4A7C15) | 1));
        let mode = if s % 2 == 0 { JitMode::Eager } else { JitMode::OnTheFly };
        let x = run!(Ref::new(), &c); *errs.entry(x.err.clone()).or_default() += 1;
        let Some((k, ..)) = diff(&c, mode) else { continue };
        let e = kinds.entry(k.clone()).or_insert((0, s)); e.0 += 1;
        if e.0 > 2 { continue }
        for i in c.fixed..c.text.len() - 1 { // a step that is not needed becomes r1 = r1
            let mut d = c.clone(); d.text[i] = insn(0xbf, 1, 1, 0, 0);
            if diff(&d, mode).is_some_and(|z| z.0 == k) { c = d }
        }
        let (_, x, y) = diff(&c, mode).unwrap();
        println!("seed {s} {mode:?} {k}\n  v3 {} lens {:?} own1 {} ro1 {}", c.v3, c.lens, c.own1, c.ro1);
        for (i, t) in c.text.iter().enumerate().skip(c.fixed) { if *t != insn(0xbf, 1, 1, 0, 0) { println!("    {i}: {:02x} d{} s{} o{} k{}", t[0], t[1] & 15, t[1] >> 4, i16::from_le_bytes([t[2], t[3]]), i32::from_le_bytes(t[4..8].try_into().unwrap())) } }
        println!("  litesvm: {} cu {}\n  here:    {} cu {}", x.err, x.cu, y.err, y.cu);
        for i in 0..2 { let (p, q) = (&x.accts[i], &y.accts[i]); if p != q { println!("  account {i}: len {} {} first byte {:?}", p.1.len(), q.1.len(), p.1.iter().zip(&q.1).position(|(a, b)| a != b).map(|f| (f, p.1[f], q.1[f]))) } }
    }
    println!("== {n} programs; kinds (count, first seed): {kinds:#?}\n{errs:?}");
}
