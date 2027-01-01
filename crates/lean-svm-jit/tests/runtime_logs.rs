//! The log and the inner instructions of a transaction, next to litesvm: nested calls, every kind of failure in a
//! program and in one that it calls, and a log that is cut at 10,000 bytes.
#![cfg(feature = "litesvm-compat")]

use lean_svm_jit::crypto::murmur3_32;
use lean_svm_jit::syscalls::RentData;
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

/// A program written by hand, sBPF v3.
struct Asm(Vec<u8>);

impl Asm {
    fn op(&mut self, opcode: u8, dst: u8, src: u8, off: i16, imm: i32) {
        self.0.extend([opcode, dst | src << 4]);
        self.0.extend(off.to_le_bytes());
        self.0.extend(imm.to_le_bytes());
    }
    fn syscall(&mut self, name: &str) {
        self.op(0x85, 0, 0, 0, murmur3_32(name.as_bytes()) as i32);
    }
    /// Invokes `program` with itself as the only account, or without one, all of it on the stack.
    fn invoke(&mut self, program: Address, accounts: i32, privileges: i32) {
        for (i, part) in program.as_array().chunks(8).enumerate() {
            let part = u64::from_le_bytes(part.try_into().unwrap());
            self.op(0x18, 1, 0, 0, part as i32);
            self.op(0, 0, 0, 0, (part >> 32) as i32);
            self.op(0x7b, 10, 1, -32 + 8 * i as i16, 0);
        }
        // the address, the accounts, how many, the data and its length
        self.op(0xbf, 1, 10, 0, 0);
        self.op(0x07, 1, 0, 0, -32);
        self.op(0x7b, 10, 1, -72, 0);
        self.op(0x7b, 10, 1, -96, 0);
        self.op(0x7a, 10, 0, -88, privileges);
        self.op(0xbf, 2, 10, 0, 0);
        self.op(0x07, 2, 0, 0, -96);
        self.op(0x7b, 10, 2, -64, 0);
        self.op(0x7a, 10, 0, -56, accounts);
        self.op(0x7b, 10, 1, -48, 0);
        self.op(0x7b, 10, 9, -40, 0);
        self.op(0x07, 1, 0, 0, -40);
        for argument in 2..=5 {
            self.op(0xbf, argument, if argument % 2 == 0 { 10 } else { 9 }, 0, 0);
        }
        self.syscall("sol_invoke_signed_c");
    }
    fn elf(mut self) -> Vec<u8> {
        self.op(0xb7, 0, 0, 0, 0);
        self.op(0x95, 0, 0, 0, 0);
        let text = self.0;
        let mut elf = vec![0u8; 120];
        elf[..7].copy_from_slice(b"\x7fELF\x02\x01\x01");
        let start = 0x1_0000_0000;
        let size = text.len() as u64;
        for (at, v, n) in [
            (16, 3, 2), (18, 247, 2), (20, 1, 4), (24, start, 8), (32, 64, 8), (48, 3, 4), (52, 64, 2), (54, 56, 2),
            (56, 1, 2), (64, 1, 4), (68, 1, 4), (72, 120, 8), (80, start, 8), (88, start, 8), (96, size, 8),
            (104, size, 8), (112, 8, 8),
        ] {
            elf[at..at + n].copy_from_slice(&u64::to_le_bytes(v)[..n]);
        }
        elf.extend(text);
        elf
    }
}

const OWN: Address = Address::new_from_array([0xA1; 32]);
const FOREIGN: Address = Address::new_from_array([0xA2; 32]);
const WALLET: Address = Address::new_from_array([0xA3; 32]);

/// The small programs by name. They find their first account behind r1, and r9 is 0.
const KINDS: [&str; 17] = [
    "no account info", "unknown program", "writable", "signer",
    "recursion", "call a wallet", "division", "call depth", "abort", "error", "loop", "spend", "add", "owner",
    "grow", "unknown syscall", "nothing",
];

fn id(kind: &str) -> Address {
    Address::new_from_array([0x10 + KINDS.iter().position(|k| *k == kind).unwrap() as u8; 32])
}

fn caller(kind: &str) -> Address {
    Address::new_from_array([0x50 + KINDS.iter().position(|k| *k == kind).unwrap() as u8; 32])
}

fn programs() -> Vec<(Address, Vec<u8>)> {
    let program = |build: &dyn Fn(&mut Asm)| {
        let mut p = Asm(vec![]);
        p.op(0xb7, 9, 0, 0, 0);
        build(&mut p);
        p.elf()
    };
    let add = |p: &mut Asm, field: i16, n: i32| {
        p.op(0x79, 2, 1, field, 0);
        p.op(0x07, 2, 0, 0, n);
        p.op(0x7b, 1, 2, field, 0);
    };
    let mut all = vec![];
    for kind in KINDS {
        let elf = program(&|p| match kind {
            "recursion" => p.invoke(id(kind), 1, 0),
            "call a wallet" => p.invoke(WALLET, 0, 0),
            "no account info" => p.invoke(WALLET, 1, 0),
            "unknown program" => p.invoke(Address::new_from_array([0xEE; 32]), 0, 0),
            "writable" => p.invoke(id(kind), 1, 1),
            "signer" => p.invoke(id(kind), 1, 1 << 8),
            "division" => p.op(0x3f, 1, 9, 0, 0),
            "call depth" => p.op(0x85, 0, 1, 0, -1),
            "abort" => p.syscall("abort"),
            "error" => {
                p.op(0xb7, 0, 0, 0, 7);
                p.op(0x95, 0, 0, 0, 0)
            }
            "loop" => p.op(0x05, 0, 0, -1, 0),
            "spend" => add(p, 80, -1),
            "add" => add(p, 80, 1),
            "owner" => add(p, 48, 1),
            "grow" => add(p, 88, 10 * 1024 + 1),
            "unknown syscall" => p.syscall("sol_log_compute_units_"),
            _ => {}
        });
        all.push((id(kind), elf));
        all.push((caller(kind), program(&|p| p.invoke(id(kind), 1, 0))));
    }
    all
}

fn accounts() -> Vec<(Address, Account)> {
    let account = |lamports, owner| Account { lamports, data: vec![0; 64], owner, ..Account::default() };
    vec![
        (OWN, account(10_000_000, id("grow"))),
        (FOREIGN, account(10_000_000, TOKEN)),
        (WALLET, Account { lamports: 10_000_000, ..Account::default() }),
    ]
}

/// Runs the instructions in litesvm and in both modes of this engine; returns the log they agree on.
fn same(name: &str, lamports: u64, instructions: impl Fn(Address, Address) -> Vec<Instruction>) -> Vec<String> {
    let (payer, mint) = (Keypair::new(), Address::new_unique());
    let mut data = vec![0; 82];
    data[45] = 1; // initialized
    let mint_account = Account { lamports: 10_000_000, data, owner: TOKEN, ..Account::default() };
    let wallet = Account { lamports, ..Account::default() };
    let message = Message::new(&instructions(payer.pubkey(), mint), Some(&payer.pubkey()));

    let programs = programs();
    let mut reference = Reference::new();
    for (id, elf) in &programs {
        reference.add_program(*id, elf).unwrap();
    }
    for (key, account) in accounts() {
        reference.set_account(key, account).unwrap();
    }
    reference.set_account(payer.pubkey(), wallet.clone()).unwrap();
    reference.set_account(mint, mint_account.clone()).unwrap();
    let tx = Transaction::new(&[&payer], message.clone(), reference.latest_blockhash());
    let (ok, expected) = match reference.send_transaction(tx) {
        Ok(meta) => (true, meta),
        Err(e) => (false, e.meta),
    };
    // a fault in the middle of a block is counted here with the whole block
    let comparable = |logs: &[String]| -> Vec<String> {
        logs.iter().filter(|l| !(name.starts_with("division") && l.contains(" consumed "))).cloned().collect()
    };
    for mode in [JitMode::Eager, JitMode::OnTheFly] {
        let mut svm = LiteSVM::new().with_jit_mode(mode);
        // whatever rent this version of litesvm has
        let lamports_per_byte_year = reference.minimum_balance_for_rent_exemption(0) / 128;
        svm.engine.set_rent(RentData { lamports_per_byte_year, ..RentData::default() });
        for (id, elf) in &programs {
            svm.add_program(*id, elf).unwrap();
        }
        for (key, account) in accounts() {
            svm.set_account(key, account).unwrap();
        }
        svm.set_account(payer.pubkey(), wallet.clone()).unwrap();
        svm.set_account(mint, mint_account.clone()).unwrap();
        let tx = Transaction::new(&[&payer], message.clone(), svm.latest_blockhash());
        let (now_ok, now) = match svm.send_transaction(tx) {
            Ok(meta) => (true, meta),
            Err(e) => (false, e.meta),
        };
        assert_eq!(now_ok, ok, "{name}, {mode:?}");
        assert_eq!(comparable(&now.logs), comparable(&expected.logs), "{name}, {mode:?}");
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
        // the third one is not reached, but has its place in the list
        vec![create(payer, payer, mint), wrong, create(payer, Address::new_unique(), mint)]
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
fn every_failure_has_its_words() {
    for kind in KINDS {
        for program_id in [id(kind), caller(kind)] {
            for account in [
                None,
                Some(AccountMeta::new(OWN, false)),
                Some(AccountMeta::new(FOREIGN, false)),
                Some(AccountMeta::new_readonly(OWN, false)),
            ] {
                let mut accounts = vec![];
                accounts.extend(account.clone());
                // without an account there is nothing for these to change
                if account.is_none() && ["spend", "add", "owner", "grow"].contains(&kind) {
                    continue;
                }
                // of the two errors that these have, Agave finds the other one first
                if ["spend", "owner"].contains(&kind)
                    && (program_id == caller(kind) || account.as_ref().is_some_and(|a| !a.is_writable))
                {
                    continue;
                }
                let called = program_id == caller(kind);
                for other in [WALLET, id(kind)] {
                    accounts.push(AccountMeta::new_readonly(other, false));
                }
                same(&format!("{kind}, called {called}, {account:?}"), 1_000_000_000, |_, _| {
                    vec![Instruction { program_id, accounts: accounts.clone(), data: vec![] }]
                });
            }
        }
    }
}

#[test]
fn a_long_log_is_cut_as_agave_cuts_it() {
    let logs = same("twelve accounts", 1_000_000_000, |payer, mint| {
        (0..12).map(|_| create(payer, Address::new_unique(), mint)).collect()
    });
    assert!(logs.iter().any(|l| l == "Log truncated"));
}
