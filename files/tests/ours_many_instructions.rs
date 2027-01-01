//! Transactions with many instructions and calls: litesvm 0.18.5 (mainnet's feature set) and this runtime must give
//! the same result, pay the same and use the same compute units.
//!
//!   cargo test --release --test many_instructions
use lean_svm_jit::{JitMode, LiteSVM as Jit};
use litesvm::LiteSVM as Ref;
use solana_account::Account;
use solana_address::Address;
use solana_instruction::{account_meta::AccountMeta, Instruction};
use solana_keypair::Keypair;
use solana_message::{Message, VersionedMessage};
use solana_signer::Signer;
use solana_transaction::versioned::VersionedTransaction;

/// `fixtures/many_instructions.rs`, built with `cargo build-sbf --arch v0` and solana-program 2.3.
const PROGRAM: &[u8] = include_bytes!("fixtures/many_instructions.so");
const PROG: Address = Address::new_from_array([0xAA; 32]);
const SYSTEM: Address = Address::new_from_array([0; 32]);

fn payer() -> Keypair {
    Keypair::new_from_array([7; 32])
}

/// Whether the transaction goes through, what the first of the staff has after it, and the compute units used.
macro_rules! run {
    ($svm:expr, $ixs:expr) => {{
        let mut svm = $svm;
        svm.airdrop(&payer().pubkey(), 100_000_000_000).unwrap();
        svm.add_program(PROG, PROGRAM).expect("load");
        for k in 1..=16 {
            svm.set_account(staff(k), Account { lamports: 10_000_000, data: vec![], owner: SYSTEM, executable: false, rent_epoch: 0 }).unwrap();
        }
        let msg = Message::new_with_blockhash($ixs, Some(&payer().pubkey()), &svm.latest_blockhash());
        assert!(65 + msg.serialize().len() <= 1232, "the transaction does not fit into a packet");
        let tx = VersionedTransaction::try_new(VersionedMessage::Legacy(msg), &[&payer()]).unwrap();
        let (ok, cu) = match svm.send_transaction(tx) { Ok(m) => (true, m.compute_units_consumed), Err(e) => (false, e.meta.compute_units_consumed) };
        (ok, svm.get_account(&staff(1)).unwrap().lamports, cu)
    }};
}

fn same(name: &str, ixs: &[Instruction]) {
    let mainnet = run!(Ref::new(), ixs);
    for mode in [JitMode::Eager, JitMode::OnTheFly] {
        let here = run!(Jit::new().with_jit_mode(mode), ixs);
        println!("{name}, {mode:?}: (ok, lamports, CU) here {here:?}, litesvm {mainnet:?}");
        assert_eq!(here, mainnet, "{name}, {mode:?}: left is this runtime, right is litesvm");
    }
}

fn staff(k: u8) -> Address {
    Address::new_from_array([k; 32])
}

/// One instruction with `rounds` transfers to each of 16 accounts; in the last round only the first `last` are paid.
fn payroll(rounds: u8, last: u8) -> Instruction {
    let mut accounts = vec![AccountMeta::new(payer().pubkey(), true)];
    accounts.extend((1..=16).map(|k| AccountMeta::new(staff(k), false)));
    accounts.push(AccountMeta::new_readonly(SYSTEM, false));
    Instruction { program_id: PROG, accounts, data: vec![rounds, last] }
}

#[test]
fn one_instruction_with_64_calls() {
    same("4 transfers to each of 16", &[payroll(4, 16)]);
}

#[test]
fn two_instructions_with_63_calls() {
    same("31 and 32 transfers", &[payroll(2, 15), payroll(2, 16)]);
}

/// Controls: these are the same already.
#[test]
fn up_to_64_in_all() {
    same("63 transfers", &[payroll(4, 15)]);
    same("31 and 31 transfers", &[payroll(2, 15), payroll(2, 15)]);
}
