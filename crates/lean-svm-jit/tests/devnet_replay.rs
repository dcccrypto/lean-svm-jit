//! A recorded window of a perpetuals exchange on devnet (Percolator: its Core with ten programs around it), replayed in
//! chain order. Each engine keeps its own accounts from the first transaction to the last. After each transaction the
//! result, compute units, fee, return data, program logs and lamports have to be the chain's, and whenever the recording
//! read an account from a node, its owner, lamports and data as well.
//!
//! The fixture holds public devnet data. Every signature is checked.
#![cfg(feature = "litesvm-compat")]

use lean_svm_jit::crypto::Sha256;
use lean_svm_jit::{JitMode, LiteSVM};
use solana_account::Account;
use solana_address::Address;
use solana_clock::Clock;
use solana_message::compiled_instruction::CompiledInstruction;
use solana_message::v0::MessageAddressTableLookup;
use solana_message::{legacy, v0, MessageHeader, VersionedMessage};
use solana_transaction::versioned::VersionedTransaction;

struct Reader<'a>(&'a [u8]);

impl<'a> Reader<'a> {
    fn take(&mut self, n: usize) -> &'a [u8] {
        let (a, b) = self.0.split_at(n);
        self.0 = b;
        a
    }
    fn array<const N: usize>(&mut self) -> [u8; N] {
        self.take(N).try_into().unwrap()
    }
    fn u8(&mut self) -> u8 {
        self.take(1)[0]
    }
    fn u32(&mut self) -> usize {
        u32::from_le_bytes(self.array()) as usize
    }
    fn u64(&mut self) -> u64 {
        u64::from_le_bytes(self.array())
    }
    fn bytes(&mut self) -> &'a [u8] {
        let n = self.u32();
        self.take(n)
    }
    fn address(&mut self) -> Address {
        Address::new_from_array(self.array())
    }
    fn account(&mut self) -> (Address, Account) {
        let (key, lamports, owner) = (self.address(), self.u64(), self.address());
        let data = self.bytes().to_vec();
        (key, Account { lamports, data, owner, executable: false, rent_epoch: u64::MAX })
    }
    /// The length of a list in a transaction: 7 bits a byte.
    fn short(&mut self) -> usize {
        let (mut n, mut shift) = (0, 0);
        loop {
            let b = self.u8() as usize;
            n |= (b & 0x7f) << shift;
            shift += 7;
            if b & 0x80 == 0 {
                return n;
            }
        }
    }
    fn short_bytes(&mut self) -> Vec<u8> {
        let n = self.short();
        self.take(n).to_vec()
    }
}

/// A transaction as it was sent.
fn transaction(wire: &[u8]) -> VersionedTransaction {
    let mut r = Reader(wire);
    let signatures = (0..r.short()).map(|_| r.array::<64>().into()).collect();
    let versioned = r.0[0] & 0x80 != 0;
    if versioned {
        assert_eq!(r.u8(), 0x80, "a version 0 message");
    }
    let header = MessageHeader {
        num_required_signatures: r.u8(),
        num_readonly_signed_accounts: r.u8(),
        num_readonly_unsigned_accounts: r.u8(),
    };
    let account_keys = (0..r.short()).map(|_| r.address()).collect();
    let recent_blockhash = r.array::<32>().into();
    let instructions = (0..r.short())
        .map(|_| CompiledInstruction { program_id_index: r.u8(), accounts: r.short_bytes(), data: r.short_bytes() })
        .collect();
    let message = if versioned {
        let address_table_lookups = (0..r.short())
            .map(|_| MessageAddressTableLookup {
                account_key: r.address(),
                writable_indexes: r.short_bytes(),
                readonly_indexes: r.short_bytes(),
            })
            .collect();
        VersionedMessage::V0(v0::Message { header, account_keys, recent_blockhash, instructions, address_table_lookups })
    } else {
        VersionedMessage::Legacy(legacy::Message { header, account_keys, recent_blockhash, instructions })
    };
    assert!(r.0.is_empty());
    VersionedTransaction { signatures, message }
}

/// (top-level instruction, stack height, program, accounts, data)
type Invoked = Vec<(u8, u8, u8, Vec<u8>, Vec<u8>)>;

/// What the instructions of a transaction invoked, as the node reports it.
fn invoked(r: &mut Reader) -> Invoked {
    let mut all = vec![];
    for _ in 0..r.u8() {
        let index = r.u8();
        for _ in 0..r.u8() {
            all.push((index, r.u8(), r.u8(), r.bytes().to_vec(), r.bytes().to_vec()));
        }
    }
    all
}

/// The lines that programs wrote, without those of the runtime.
fn program_lines(logs: &[String]) -> Vec<&String> {
    let said = |l: &&String| ["Program log:", "Program data:", "Program return:", "Program consumption:"].iter().any(|p| l.starts_with(p));
    logs.iter().filter(said).collect()
}

fn replay(mode: JitMode) {
    let out = std::process::Command::new("gzip")
        .args(["-dc", concat!(env!("CARGO_MANIFEST_DIR"), "/tests/fixtures/percolator_devnet.bin.gz")])
        .output()
        .expect("gzip -dc");
    assert!(out.status.success());
    let mut r = Reader(&out.stdout);
    let mut svm = LiteSVM::new().with_jit_mode(mode).with_blockhash_check(false);
    let (epoch_start_timestamp, epoch, leader_schedule_epoch) = (r.u64() as i64, r.u64(), r.u64());
    for _ in 0..r.u32() {
        let (program, account) = r.account();
        let (programdata, code) = r.account();
        svm.add_program(program, &code.data[45..]).expect("the program loads");
        svm.set_account(programdata, code).unwrap();
        svm.set_account(program, Account { executable: true, ..account }).unwrap();
    }
    let (mut transactions, mut units, mut checked) = (0, 0, 0);
    for _ in 0..r.u32() {
        match r.u8() {
            // an account as it was before the next transaction, where something outside the recording wrote it
            1 => {
                let (key, account) = r.account();
                svm.set_account(key, account).unwrap();
            }
            2 => {
                let (slot, unix_timestamp) = (r.u64(), r.u64() as i64);
                svm.set_sysvar(&Clock { slot, epoch_start_timestamp, epoch, leader_schedule_epoch, unix_timestamp });
                let tx = transaction(r.bytes());
                let name = format!("{mode:?}, slot {slot}, {}", tx.signatures[0]);
                let error = std::str::from_utf8(r.bytes()).unwrap();
                let (cu, fee, returned) = (r.u64(), r.u64(), r.bytes());
                let logs: Vec<String> = std::str::from_utf8(r.bytes()).unwrap().split('\n').map(String::from).collect();
                let _invoked = invoked(&mut r);
                let (result, meta) = match svm.send_transaction(tx) {
                    Ok(meta) => (String::new(), meta),
                    Err(e) => (format!("{:?}", e.err), e.meta),
                };
                let result = result.strip_prefix("Builtin(").and_then(|e| e.strip_suffix(')')).unwrap_or(&result);
                assert_eq!(result, error, "result: {name}");
                assert_eq!(meta.compute_units_consumed, cu, "compute units: {name}");
                assert_eq!(meta.fee, fee, "fee: {name}");
                if error.is_empty() {
                    assert_eq!(meta.return_data.data, returned, "return data: {name}");
                }
                assert_eq!(program_lines(&meta.logs), program_lines(&logs), "logs: {name}");
                for _ in 0..r.u8() {
                    if r.u8() == 0 {
                        let (key, lamports) = (r.address(), r.u64());
                        assert_eq!(svm.get_account(&key).map_or(0, |a| a.lamports), lamports, "lamports of {key}: {name}");
                    }
                }
                transactions += 1;
                units += cu;
            }
            3 => {
                let (key, hash) = (r.address(), r.array::<32>());
                let a = svm.get_account(&key).unwrap_or_default();
                let now = Sha256::hash_slices(&[&a.lamports.to_le_bytes(), &a.owner.to_bytes(), &a.data]);
                assert_eq!(now, hash, "{mode:?}: {key} after {transactions} transactions");
                checked += 1;
            }
            tag => panic!("event {tag}"),
        }
    }
    assert!(r.0.is_empty() && transactions > 0 && checked > 0);
    println!("{mode:?}: {transactions} transactions, {units} compute units, {checked} accounts read from the chain");
}

#[test]
fn a_recorded_exchange_replays_as_on_the_chain_eager() {
    replay(JitMode::Eager);
}

#[test]
fn a_recorded_exchange_replays_as_on_the_chain_on_the_fly() {
    replay(JitMode::OnTheFly);
}
