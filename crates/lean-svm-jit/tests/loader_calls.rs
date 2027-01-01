//! The upgradeable loader calls the System Program in DeployWithMaxDataLen and, when rent is due, in ExtendProgram.
//! Put as crates/lean-svm-jit/tests/loader_calls.rs:  cargo test --release --test loader_calls
use agave_feature_set::loader_v3_minimum_extend_program_size;
use lean_svm_jit::builtins::BPF_LOADER_UPGRADEABLE_ID;
use lean_svm_jit::crypto::find_program_address;
use lean_svm_jit::LiteSVM as Jit;
use litesvm::LiteSVM as Agave;
use solana_account::Account;
use solana_address::Address;
use solana_instruction::{AccountMeta, Instruction};
use solana_keypair::Keypair;
use solana_message::Message;
use solana_signer::Signer;
use solana_transaction::Transaction;

const LOADER: Address = Address::new_from_array(BPF_LOADER_UPGRADEABLE_ID);
const SYSTEM: Address = Address::new_from_array([0; 32]);
const RENT: Address = Address::from_str_const("SysvarRent111111111111111111111111111111111");
const CLOCK: Address = Address::from_str_const("SysvarC1ock11111111111111111111111111111111");
const NOOP: Address = Address::new_from_array([0x11; 32]);

fn signer(n: u8) -> Keypair {
    Keypair::new_from_array([n; 32])
}
fn key(n: u8) -> Address {
    Address::new_from_array([n; 32])
}
/// A program that returns 0, as an sBPF v3 file.
fn elf() -> Vec<u8> {
    let text = [[0xb7u8, 0, 0, 0, 0, 0, 0, 0], [0x95, 0, 0, 0, 0, 0, 0, 0]].concat();
    let mut elf = vec![0u8; 120];
    elf[..7].copy_from_slice(b"\x7fELF\x02\x01\x01");
    let mut put = |at: usize, v: u64, n: usize| elf[at..at + n].copy_from_slice(&v.to_le_bytes()[..n]);
    for (at, v, n) in [(16, 3, 2), (18, 247, 2), (20, 1, 4), (24, 1 << 32, 8), (32, 64, 8), (48, 3, 4), (52, 64, 2),
        (54, 56, 2), (56, 1, 2), (64, 1, 4), (68, 1, 4), (72, 120, 8), (80, 1 << 32, 8), (88, 1 << 32, 8),
        (96, text.len() as u64, 8), (104, text.len() as u64, 8), (112, 8, 8)] {
        put(at, v, n);
    }
    [elf, text].concat()
}
fn programdata_of(p: Address) -> Address {
    Address::new_from_array(find_program_address(&[&p.to_bytes()], &BPF_LOADER_UPGRADEABLE_ID).unwrap().0)
}
fn account(owner: Address, lamports: u64, data: Vec<u8>) -> Account {
    Account { lamports, data, owner, executable: false, rent_epoch: u64::MAX }
}

/// The loader instruction, and then `more` instructions of a program that does nothing.
fn transaction(first: &str, more: usize) -> Vec<Instruction> {
    let meta = |k: Address, s: bool, w: bool| AccountMeta { pubkey: k, is_signer: s, is_writable: w };
    let (payer, authority) = (signer(3).pubkey(), signer(2).pubkey());
    let loader = if first == "deploy" {
        Instruction {
            program_id: LOADER,
            accounts: vec![meta(payer, true, true), meta(programdata_of(key(21)), false, true), meta(key(21), false, true),
                meta(key(22), false, true), meta(RENT, false, false), meta(CLOCK, false, false), meta(SYSTEM, false, false),
                meta(authority, true, false)],
            data: [&2u32.to_le_bytes()[..], &500u64.to_le_bytes()].concat(),
        }
    } else {
        Instruction {
            program_id: LOADER,
            accounts: vec![meta(programdata_of(key(23)), false, true), meta(key(23), false, true), meta(SYSTEM, false, false),
                meta(payer, true, true)],
            data: [&6u32.to_le_bytes()[..], &10_240u32.to_le_bytes()].concat(),
        }
    };
    let mut all = vec![loader];
    all.extend(vec![Instruction { program_id: NOOP, accounts: vec![], data: vec![] }; more]);
    all
}

macro_rules! run {
    ($svm:expr, $ixs:expr) => {{
        let mut svm = $svm;
        svm.warp_to_slot(1_000);
        for k in [2u8, 3, 9] {
            svm.set_account(signer(k).pubkey(), account(SYSTEM, 5_000_000_000, vec![])).unwrap();
        }
        svm.add_program(NOOP, &elf()).expect("load");
        let state = |tag: u32, rest: &[&[u8]]| [&tag.to_le_bytes()[..], &rest.concat()].concat();
        let auth = [&[1u8][..], signer(2).pubkey().as_ref()].concat();
        svm.set_account(key(21), account(LOADER, 1_000_000_000, vec![0; 36])).unwrap();
        svm.set_account(key(22), account(LOADER, 1_000_000_000, state(1, &[&auth, &elf()]))).unwrap();
        let pd = programdata_of(key(23));
        svm.set_account(pd, account(LOADER, 2_000_000, state(3, &[&5u64.to_le_bytes(), &auth, &elf()]))).unwrap();
        let mut live = account(LOADER, 1_000_000_000, state(2, &[pd.as_ref()]));
        live.executable = true;
        svm.set_account(key(23), live).unwrap();
        let message = Message::new($ixs, Some(&signer(9).pubkey()));
        let all = [signer(9), signer(2), signer(3)];
        let n = message.header.num_required_signatures as usize;
        let signers: Vec<&Keypair> = message.account_keys[..n].iter().map(|k| all.iter().find(|s| s.pubkey() == *k).unwrap()).collect();
        let hash = svm.latest_blockhash();
        match svm.send_transaction(Transaction::new(&signers, message.clone(), hash)) {
            Ok(_) => "ok".to_string(),
            Err(failed) => {
                let err = format!("{:?}", failed.err);
                if err.contains("MaxInstructionTraceLengthExceeded") { "too many".to_string() } else { err }
            }
        }
    }};
}

#[test]
fn calls_of_the_loader_are_instructions() {
    let mut wrong = vec![];
    for first in ["deploy", "extend"] {
        for (more, expected) in [(62, "ok"), (63, "too many")] {
            let mut features = Agave::mainnet_feature_set();
            features.activate(&loader_v3_minimum_extend_program_size::ID, 0);
            let mut jit = Jit::new();
            jit.engine.set_rent(lean_svm_jit::syscalls::RentData { lamports_per_byte_year: 5080, ..Default::default() });
            let ixs = transaction(first, more);
            let reference = run!(Agave::new().with_feature_set(features), &ixs);
            let here = run!(jit, &ixs);
            assert_eq!(reference, expected, "{first} + {more} in litesvm");
            if here != reference {
                wrong.push(format!("{first} + {more}: litesvm {reference}, here {here}"));
            }
        }
    }
    assert!(wrong.is_empty(), "{wrong:#?}");
}
