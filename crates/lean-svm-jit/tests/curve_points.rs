//! Encodings of points for the alt_bn128 syscalls: litesvm 0.18.5 (mainnet's feature set) and this runtime must give
//! the same answers, pay the same and use the same compute units.
//!
//!   cargo test --release --test curve_points
use lean_svm_jit::{JitMode, LiteSVM as Jit};
use litesvm::LiteSVM as Ref;
use solana_account::Account;
use solana_address::Address;
use solana_instruction::{account_meta::AccountMeta, Instruction};
use solana_keypair::Keypair;
use solana_message::{Message, VersionedMessage};
use solana_signer::Signer;
use solana_transaction::versioned::VersionedTransaction;

/// `fixtures/curve_points.rs`, built with `cargo build-sbf --arch v0` and solana-program 2.3.
const PROGRAM: &[u8] = include_bytes!("fixtures/curve_points.so");
const PROG: Address = Address::new_from_array([0xAA; 32]);
const VAULT: Address = Address::new_from_array([1; 32]);
const PAID: Address = Address::new_from_array([2; 32]);

fn payer() -> Keypair {
    Keypair::new_from_array([7; 32])
}

/// Whether the transaction goes through, what the one who is paid has after it, the return data, and the compute units used.
macro_rules! run {
    ($svm:expr, $ixs:expr) => {{
        let mut svm = $svm;
        svm.airdrop(&payer().pubkey(), 100_000_000_000).unwrap();
        svm.add_program(PROG, PROGRAM).expect("load");
        svm.set_account(VAULT, Account { lamports: 5_000_000_000, data: vec![0; 256], owner: PROG, executable: false, rent_epoch: 0 }).unwrap();
        svm.set_account(PAID, Account { lamports: 1_000_000_000, data: vec![], owner: Address::new_from_array([0; 32]), executable: false, rent_epoch: 0 }).unwrap();
        let msg = Message::new_with_blockhash($ixs, Some(&payer().pubkey()), &svm.latest_blockhash());
        assert!(65 + msg.serialize().len() <= 1232, "the transaction does not fit into a packet");
        let tx = VersionedTransaction::try_new(VersionedMessage::Legacy(msg), &[&payer()]).unwrap();
        let (ok, meta) = match svm.send_transaction(tx) { Ok(m) => (true, m), Err(e) => (false, e.meta) };
        // The chain cuts the zeros at the end off.
        let mut ret = meta.return_data.data.to_vec();
        ret.resize(129, 0);
        let cu = meta.compute_units_consumed;
        (ok, svm.get_account(&PAID).unwrap().lamports, ret.iter().map(|b| format!("{b:02x}")).collect::<String>(), cu)
    }};
}

fn same(name: &str, ixs: &[Instruction]) {
    let mainnet = run!(Ref::new(), ixs);
    // A syscall that refuses its input answers 1: the program goes on, and only the second of two same claims fails.
    assert!(mainnet.0 || ixs.len() == 2, "{name}: {mainnet:?}");
    for mode in [JitMode::Eager, JitMode::OnTheFly] {
        let here = run!(Jit::new().with_jit_mode(mode), ixs);
        println!("{name}, {mode:?}: (ok, lamports, return data, CU) here {here:?}, litesvm {mainnet:?}");
        assert_eq!(here, mainnet, "{name}, {mode:?}: left is this runtime, right is litesvm");
    }
}

fn hex(s: &str) -> Vec<u8> {
    (0..s.len()).step_by(2).map(|i| u8::from_str_radix(&s[i..i + 2], 16).unwrap()).collect()
}
/// A signature of the voucher, x and y.
fn signature() -> Vec<u8> {
    hex("1ed231b62f9c8360c813c7574dfa6cd033e8e0216398ae3d93665cf5085663fb\
         2d073b27a592d5cf924896f7db7f921d56e75f41b5f77c5fba235b10deae15c9")
}
/// The generator of G2: x (two parts), y (two parts).
fn g2() -> Vec<u8> {
    hex("198e9393920d483a7260bfb731fb5d25f1aa493335a9e71297e485b7aef312c2\
         1800deef121f1e76426a00665e5c4479674322d4f75edadd46debd5cd992f6ed\
         090689d0585ff075ec9e99ad690c3395bc4b313370b38ef355acdadcd122975b\
         12c85ea5db8c6deb4aab71808dcb408fe3d1e7690c43d37b4ce6cc0166fa7daa")
}
/// `point` with `bits` set in the top byte of its y.
fn marked(mut point: Vec<u8>, bits: u8) -> Vec<u8> {
    let y = point.len() / 2;
    point[y] |= bits;
    point
}
fn claim(signature: Vec<u8>) -> Instruction {
    Instruction { program_id: PROG, accounts: vec![AccountMeta::new(VAULT, false), AccountMeta::new(PAID, false)], data: [vec![0], signature].concat() }
}
/// One syscall: group operation (0) or compression (1), the operation, its input.
fn syscall(kind: u8, op: u8, input: &[&[u8]]) -> Instruction {
    Instruction { program_id: PROG, accounts: vec![], data: [vec![1, kind, op], input.concat()].concat() }
}
const SCALAR: [u8; 32] = [3; 32];

#[test]
fn two_claims() {
    same("a claim, and one with bit 7 of y set", &[claim(signature()), claim(marked(signature(), 0x80))]);
}

#[test]
fn g1_marked() {
    for bits in [0x80, 0x40] {
        let p = marked(signature(), bits);
        same(&format!("G1 add, {bits:#x}"), &[syscall(0, 0, &[&p, &signature()])]);
        same(&format!("G1 mul, {bits:#x}"), &[syscall(0, 2, &[&p, &SCALAR])]);
        same(&format!("pairing, {bits:#x}"), &[syscall(0, 3, &[&p, &g2()])]);
        same(&format!("G1 compress, {bits:#x}"), &[syscall(1, 0, &[&p])]);
    }
}

#[test]
fn g2_marked() {
    for bits in [0x80, 0x40] {
        let p = marked(g2(), bits);
        same(&format!("G2 add, {bits:#x}"), &[syscall(0, 4, &[&p, &g2()])]);
        same(&format!("G2 mul, {bits:#x}"), &[syscall(0, 6, &[&p, &SCALAR])]);
        same(&format!("pairing, G2 {bits:#x}"), &[syscall(0, 3, &[&signature(), &p])]);
        same(&format!("G2 compress, {bits:#x}"), &[syscall(1, 2, &[&p])]);
    }
}

/// Infinity, with bytes left in the rest.
#[test]
fn compressed_infinity() {
    same("G1 decompress", &[syscall(1, 1, &[&[0x40], &[1; 31]])]);
    same("G2 decompress", &[syscall(1, 3, &[&[0x40], &[1; 63]])]);
}

/// Points that are not on the curve, or on the curve of G2 and not in the group.
#[test]
fn other_points() {
    same("G1 compress of x = 1, y = 1", &[syscall(1, 0, &[&[0; 31], &[1], &[0; 31], &[1]])]);
    same("G2 compress of ones", &[syscall(1, 2, &[&[1; 128]])]);
    let one = [&[0u8; 63][..], &[1]].concat();
    same("G2 decompress of x = 1", &[syscall(1, 3, &[&one])]);
    let (_, _, ret, _) = run!(Ref::new(), &[syscall(1, 3, &[&one])]);
    same("G2 add of that point", &[syscall(0, 4, &[&hex(&ret[2..]), &g2()])]);
}

/// Controls: these are the same already.
#[test]
fn plain() {
    same("a claim", &[claim(signature())]);
    same("the same claim twice", &[claim(signature()), claim(signature())]);
    same("bits 7 and 6 of y", &[syscall(0, 2, &[&marked(signature(), 0xc0), &SCALAR])]);
    same("G1 mul", &[syscall(0, 2, &[&signature(), &SCALAR])]);
    same("G2 add", &[syscall(0, 4, &[&g2(), &g2()])]);
    same("G2 compress", &[syscall(1, 2, &[&g2()])]);
}
