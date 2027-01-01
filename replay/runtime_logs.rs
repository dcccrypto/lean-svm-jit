//! The log and the inner instructions of a transaction, next to litesvm: nested calls, a call that fails, and a log that
//! is cut at 10,000 bytes.
#![cfg(feature = "litesvm-compat")]

use lean_svm_jit::{JitMode, LiteSVM};
use litesvm::LiteSVM as Reference;
use solana_account::Account;
use solana_address::Address;
use solana_instruction::{AccountMeta, Instruction};
use solana_keypair::Keypair;
use solana_message::Message;
use solana_signer::Signer;
use solana_transaction::Transaction;

const TOKEN: Address = Address::from_str_const("TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA");
const ATA: Address = Address::from_str_const("ATokenGPvbdGVxr1b2hvZbsiqW5xWH25efTNsLJA8knL");
const SYSTEM: Address = Address::from_str_const("11111111111111111111111111111111");

/// Creates the token account of `owner`, in several nested calls.
fn create(payer: Address, owner: Address, mint: Address) -> Instruction {
    let account = Address::find_program_address(&[owner.as_ref(), TOKEN.as_ref(), mint.as_ref()], &ATA).0;
    let accounts = vec![
        AccountMeta::new(payer, true),
        AccountMeta::new(account, false),
        AccountMeta::new_readonly(owner, false),
        AccountMeta::new_readonly(mint, false),
        AccountMeta::new_readonly(SYSTEM, false),
        AccountMeta::new_readonly(TOKEN, false),
    ];
    Instruction { program_id: ATA, accounts, data: vec![0] }
}

/// Runs the instructions in litesvm and in both modes of this engine; returns the log they agree on.
fn same(name: &str, lamports: u64, instructions: impl Fn(Address, Address) -> Vec<Instruction>) -> Vec<String> {
    let (payer, mint) = (Keypair::new(), Address::new_unique());
    let mut data = vec![0; 82];
    data[45] = 1; // initialized
    let mint_account = Account { lamports: 10_000_000, data, owner: TOKEN, ..Account::default() };
    let wallet = Account { lamports, ..Account::default() };
    let message = Message::new(&instructions(payer.pubkey(), mint), Some(&payer.pubkey()));

    let mut reference = Reference::new();
    reference.set_account(payer.pubkey(), wallet.clone()).unwrap();
    reference.set_account(mint, mint_account.clone()).unwrap();
    let tx = Transaction::new(&[&payer], message.clone(), reference.latest_blockhash());
    let (ok, expected) = match reference.send_transaction(tx) {
        Ok(meta) => (true, meta),
        Err(e) => (false, e.meta),
    };
    for mode in [JitMode::Eager, JitMode::OnTheFly] {
        let mut svm = LiteSVM::new().with_jit_mode(mode);
        svm.set_account(payer.pubkey(), wallet.clone()).unwrap();
        svm.set_account(mint, mint_account.clone()).unwrap();
        let tx = Transaction::new(&[&payer], message.clone(), svm.latest_blockhash());
        let (now_ok, now) = match svm.send_transaction(tx) {
            Ok(meta) => (true, meta),
            Err(e) => (false, e.meta),
        };
        assert_eq!(now_ok, ok, "{name}, {mode:?}");
        assert_eq!(now.logs, expected.logs, "{name}, {mode:?}");
        assert_eq!(now.inner_instructions, expected.inner_instructions, "{name}, {mode:?}");
    }
    expected.logs
}

#[test]
fn nested_calls_are_logged_and_listed() {
    let logs = same("one account", 1_000_000_000, |payer, mint| vec![create(payer, Address::new_unique(), mint)]);
    assert!(logs.iter().any(|l| l.ends_with(" invoke [2]")));
}

#[test]
fn a_failing_instruction_names_its_error() {
    // the second instruction finds the account there already
    let logs = same("twice", 1_000_000_000, |payer, mint| {
        let mut wrong = create(payer, payer, mint);
        wrong.accounts[3].pubkey = TOKEN;
        vec![create(payer, payer, mint), wrong]
    });
    assert!(logs.last().unwrap().contains(" failed: "));
}

#[test]
fn whoever_runs_out_of_units_says_so() {
    // the account is created in nested calls, with a limit that ends in each part of it
    for limit in (600..24_000).step_by(397) {
        let logs = same(&format!("limit {limit}"), 1_000_000_000, |payer, mint| {
            let mut data = vec![2];
            data.extend(u32::to_le_bytes(limit));
            let budget = Address::from_str_const("ComputeBudget111111111111111111111111111111");
            vec![Instruction { program_id: budget, accounts: vec![], data }, create(payer, Address::new_unique(), mint)]
        });
        assert!(limit > 600 || logs.last().unwrap().contains(" failed: "));
    }
}

#[test]
fn a_long_log_is_cut_as_agave_cuts_it() {
    let logs = same("twelve accounts", 1_000_000_000, |payer, mint| {
        (0..12).map(|_| create(payer, Address::new_unique(), mint)).collect()
    });
    assert!(logs.iter().any(|l| l == "Log truncated"));
}
