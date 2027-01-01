//! Every alt_bn128 operation, both byte orders, as syscalls in litesvm 0.18.5 (mainnet features) and here:
//! a fixed set with the flags on every coordinate, odd lengths, then random inputs for SECONDS seconds.
use lean_svm_jit::{JitMode, LiteSVM as Jit};
use litesvm::LiteSVM as Ref;
use solana_address::Address;
use solana_instruction::Instruction;
use solana_keypair::Keypair;
use solana_message::{Message, VersionedMessage};
use solana_signer::Signer;
use solana_transaction::versioned::VersionedTransaction;
use std::collections::BTreeMap;

const PROGRAM: &[u8] = include_bytes!("fixtures/curve_points.so");
const PROG: Address = Address::new_from_array([0xAA; 32]);

fn payer() -> Keypair {
    Keypair::new_from_array([7; 32])
}

type Out = (bool, Vec<u8>, u64, String);

macro_rules! call {
    ($svm:expr, $kind:expr, $op:expr, $input:expr) => {{
        let svm = &mut $svm;
        svm.expire_blockhash();
        let ix = Instruction { program_id: PROG, accounts: vec![], data: [&[1u8, $kind, $op][..], $input].concat() };
        let msg = Message::new_with_blockhash(&[ix], Some(&payer().pubkey()), &svm.latest_blockhash());
        let tx = VersionedTransaction::try_new(VersionedMessage::Legacy(msg), &[&payer()]).unwrap();
        match svm.send_transaction(tx) {
            Ok(m) => (true, m.return_data.data.to_vec(), m.compute_units_consumed, String::new()),
            Err(e) => {
                let s = format!("{:?}", e.err);
                let s = s.strip_prefix("InstructionError(0, ").and_then(|r| r.strip_suffix(')')).unwrap_or(&s).to_string();
                (false, vec![], e.meta.compute_units_consumed, s)
            }
        }
    }};
}

struct Both {
    reference: Ref,
    jit: [Jit; 2],
    cases: u64,
    answered: BTreeMap<(u8, u8), (u64, u64)>,
    wrong: BTreeMap<(u8, u8), (u64, String)>,
}

impl Both {
    fn new() -> Self {
        let mut reference = Ref::new().with_feature_set(Ref::mainnet_feature_set());
        let mut jit = [JitMode::Eager, JitMode::OnTheFly].map(|m| Jit::new().with_jit_mode(m));
        reference.airdrop(&payer().pubkey(), 1_000_000_000_000).unwrap();
        reference.add_program(PROG, PROGRAM).expect("load");
        for j in &mut jit {
            j.airdrop(&payer().pubkey(), 1_000_000_000_000).unwrap();
            j.add_program(PROG, PROGRAM).expect("load");
        }
        Both { reference, jit, cases: 0, answered: BTreeMap::new(), wrong: BTreeMap::new() }
    }
    fn same(&mut self, kind: u8, op: u8, input: &[u8]) -> Out {
        self.cases += 1;
        let want: Out = call!(self.reference, kind, op, input);
        let k = self.answered.entry((kind, op)).or_default();
        if want.0 && want.1.first() == Some(&0) { k.0 += 1 } else { k.1 += 1 }
        for (i, j) in self.jit.iter_mut().enumerate() {
            let mut here: Out = call!(*j, kind, op, input);
            // The drop-in engine names an aborted syscall otherwise; it did so before these changes.
            if here.3 == "SyscallAbort" && want.3 == "ProgramFailedToComplete" {
                here.3 = want.3.clone();
            }
            if here != want {
                let hex = |b: &[u8]| b.iter().map(|b| format!("{b:02x}")).collect::<String>();
                let e = self.wrong.entry((kind, op)).or_insert((0, format!(
                    "mode {i}, input {} | litesvm ok={} cu={} {} {} | here ok={} cu={} {} {}",
                    hex(input), want.0, want.2, want.3, hex(&want.1), here.0, here.2, here.3, hex(&here.1))));
                e.0 += 1;
            }
        }
        want
    }
}

fn hex(s: &str) -> Vec<u8> {
    (0..s.len()).step_by(2).map(|i| u8::from_str_radix(&s[i..i + 2], 16).unwrap()).collect()
}
const P: &str = "30644e72e131a029b85045b68181585d97816a916871ca8d3c208c16d87cfd47";
const R: &str = "30644e72e131a029b85045b68181585d2833e84879b9709143e1f593f0000001";
fn word(k: u8) -> Vec<u8> {
    let mut v = vec![0; 32];
    v[31] = k;
    v
}
/// Big-endian G1 points: a signature, the generator, infinity, not on the curve, coordinates at or above the modulus.
fn g1s() -> Vec<Vec<u8>> {
    vec![
        hex("1ed231b62f9c8360c813c7574dfa6cd033e8e0216398ae3d93665cf5085663fb2d073b27a592d5cf924896f7db7f921d56e75f41b5f77c5fba235b10deae15c9"),
        [word(1), word(2)].concat(),
        vec![0; 64],
        [word(1), word(1)].concat(),
        [hex(P), word(2)].concat(),
        [word(1), hex(P)].concat(),
    ]
}
fn g2gen() -> Vec<u8> {
    hex("198e9393920d483a7260bfb731fb5d25f1aa493335a9e71297e485b7aef312c21800deef121f1e76426a00665e5c4479674322d4f75edadd46debd5cd992f6ed090689d0585ff075ec9e99ad690c3395bc4b313370b38ef355acdadcd122975b12c85ea5db8c6deb4aab71808dcb408fe3d1e7690c43d37b4ce6cc0166fa7daa")
}
/// Each 32-byte word (BE) or the whole `width` (LE form) turned round.
fn turned(v: &[u8], width: usize) -> Vec<u8> {
    v.chunks(width).flat_map(|c| c.iter().rev().copied().collect::<Vec<_>>()).collect()
}
/// The input as it is, and with each flag pattern on the top byte of every coordinate word.
fn flagged(v: &[u8], be: bool, skip_tail: usize) -> Vec<Vec<u8>> {
    let mut out = vec![v.to_vec()];
    for w in 0..(v.len() - skip_tail) / 32 {
        for bits in [0x40u8, 0x80, 0xc0] {
            let mut x = v.to_vec();
            x[w * 32 + if be { 0 } else { 31 }] |= bits;
            out.push(x);
        }
    }
    out
}

struct Rng(u64);
impl Rng {
    fn n(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0.wrapping_mul(0x2545F4914F6CDD1D) >> 11
    }
    fn to(&mut self, k: usize) -> usize {
        (self.n() % k as u64) as usize
    }
}

#[test]
fn every_operation_as_litesvm() {
    let mut b = Both::new();
    // A G2 point outside the group, from the reference.
    let one = [&[0u8; 63][..], &[1]].concat();
    let off = b.same(1, 3, &one);
    let mut g2s = vec![g2gen(), vec![0; 128], vec![1; 128], [hex(P), g2gen()[32..].to_vec()].concat()];
    if off.0 && off.1.first() == Some(&0) {
        let mut p = off.1[1..].to_vec();
        p.resize(128, 0);
        g2s.push(p);
    }
    let g1s = g1s();
    let mut fixed: BTreeMap<(u8, u8), Vec<Vec<u8>>> = BTreeMap::new();
    for be in [true, false] {
        let le = if be { 0 } else { 0x80u8 };
        let g1: Vec<Vec<u8>> = g1s.iter().map(|p| if be { p.clone() } else { turned(p, 32) }).collect();
        let g2: Vec<Vec<u8>> = g2s.iter().map(|p| if be { p.clone() } else { turned(p, 64) }).collect();
        let scalars: Vec<Vec<u8>> = [word(0), word(3), hex(R), vec![0xff; 32]].iter().map(|s| if be { s.clone() } else { turned(s, 32) }).collect();
        for op in [0u8, 1] {
            for p in &g1 {
                for q in &g1 {
                    fixed.entry((0, op | le)).or_default().extend(flagged(&[p.clone(), q.clone()].concat(), be, 0));
                }
            }
        }
        for p in &g1 {
            for s in &scalars {
                fixed.entry((0, 2 | le)).or_default().extend(flagged(&[p.clone(), s.clone()].concat(), be, 32));
            }
            for q in &g2 {
                fixed.entry((0, 3 | le)).or_default().extend(flagged(&[p.clone(), q.clone()].concat(), be, 0));
            }
            fixed.entry((1, le)).or_default().extend(flagged(p, be, 0));
        }
        for op in [4u8, 5] {
            for p in &g2 {
                for q in &g2 {
                    fixed.entry((0, op | le)).or_default().extend(flagged(&[p.clone(), q.clone()].concat(), be, 0));
                }
            }
        }
        for p in &g2 {
            for s in &scalars {
                fixed.entry((0, 6 | le)).or_default().extend(flagged(&[p.clone(), s.clone()].concat(), be, 32));
            }
            fixed.entry((1, 2 | le)).or_default().extend(flagged(p, be, 0));
        }
        // Compressed: x alone; zero, small, at the modulus, and that of the points above.
        let small: Vec<Vec<u8>> = [word(0), word(1), word(4), hex(P)].iter().chain([&g1s[0][..32].to_vec()]).map(|x| if be { x.clone() } else { turned(x, 32) }).collect();
        for x in &small {
            fixed.entry((1, 1 | le)).or_default().extend(flagged(x, be, 0));
        }
        let wide: Vec<Vec<u8>> = vec![vec![0; 64], one.clone(), [vec![0; 32], word(1)].concat(), g2gen()[..64].to_vec(), [hex(P), word(1)].concat(), vec![1; 64]];
        for x in wide {
            let x = if be { x } else { turned(&x, 64) };
            fixed.entry((1, 3 | le)).or_default().extend(flagged(&x, be, 0));
        }
    }
    for ((kind, op), inputs) in &fixed {
        for input in inputs {
            if 2 + input.len() < 1000 {
                b.same(*kind, *op, input);
            }
        }
    }
    let after_fixed = b.cases;
    // Odd lengths of each operation, and operation numbers that do not exist.
    for kind in [0u8, 1] {
        for op in (0u8..9).chain(0x80..0x89).chain([0x40, 0xff]) {
            for len in [0usize, 1, 31, 32, 33, 63, 64, 65, 95, 96, 97, 127, 128, 129, 191, 192, 193, 255, 256, 257, 383, 384, 385, 576] {
                b.same(kind, op, &vec![0; len]);
                let mut v = [g1s[1].clone(), g2gen(), g1s[1].clone(), g2gen(), g1s[1].clone(), g2gen()].concat();
                v.resize(len, 0);
                b.same(kind, op, &v);
            }
        }
    }
    let after_lengths = b.cases;
    // Random: a fixed input, altered.
    let secs: u64 = std::env::var("SECONDS_RANDOM").ok().and_then(|s| s.parse().ok()).unwrap_or(20);
    let mut r = Rng(std::env::var("SEED").ok().and_then(|s| s.parse().ok()).unwrap_or(1));
    let keys: Vec<(u8, u8)> = fixed.keys().copied().collect();
    let end = std::time::Instant::now() + std::time::Duration::from_secs(secs);
    while std::time::Instant::now() < end {
        let k = keys[r.to(keys.len())];
        let mut v = fixed[&k][r.to(fixed[&k].len())].clone();
        if 2 + v.len() >= 1000 {
            continue;
        }
        for _ in 0..r.to(3) + 1 {
            let i = r.to(v.len());
            match r.to(5) {
                0 => v[i] ^= 1 << r.to(8),
                1 => { let a = i / 32 * 32; let at = a + if k.1 < 0x80 { 0 } else { 31.min(v.len() - 1 - a) }; v[at] ^= [0x40u8, 0x80, 0xc0][r.to(3)] }
                2 => v[i] = r.n() as u8,
                3 => { let a = i / 32 * 32; let e = (a + 32).min(v.len()); v[a..e].iter_mut().for_each(|x| *x = 0) }
                _ => { let a = i / 32 * 32; let e = (a + 32).min(v.len()); let t = v[..e - a].to_vec(); v[a..e].copy_from_slice(&t) }
            }
        }
        b.same(k.0, k.1, &v);
    }
    println!("cases: {after_fixed} fixed, {} odd lengths, {} random", after_lengths - after_fixed, b.cases - after_lengths);
    println!("(kind, op) -> (syscall answered 0, other) in litesvm: {:?}", b.answered);
    for (k, (n, e)) in &b.wrong {
        println!("DIFF kind {} op {:#x}: {n} times, e.g. {e}", k.0, k.1);
    }
    assert!(b.wrong.is_empty(), "{} operations differ", b.wrong.len());
}
