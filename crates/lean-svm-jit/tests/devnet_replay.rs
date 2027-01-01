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

struct Sent {
    clock: Clock,
    tx: VersionedTransaction,
    error: String,
    units: u64,
    fee: u64,
    returned: Vec<u8>,
    logs: Vec<String>,
    _invoked: Invoked,
    /// What the accounts hold afterwards, without programs and sysvars.
    lamports: Vec<(Address, u64)>,
}

enum Event {
    /// An account as it was before the next transaction, where something outside the recording wrote it.
    Set(Address, Account),
    Sent(Box<Sent>),
    /// What a node gave for an account: the hash of its lamports, owner and data.
    Read(Address, [u8; 32]),
}

struct Recording {
    /// Each program with its account and the one that holds its code.
    programs: Vec<[(Address, Account); 2]>,
    events: Vec<Event>,
}

fn recording() -> Recording {
    let out = std::process::Command::new("gzip")
        .args(["-dc", concat!(env!("CARGO_MANIFEST_DIR"), "/tests/fixtures/percolator_devnet.bin.gz")])
        .output()
        .expect("gzip -dc");
    assert!(out.status.success());
    let mut r = Reader(&out.stdout);
    let (epoch_start_timestamp, epoch, leader_schedule_epoch) = (r.u64() as i64, r.u64(), r.u64());
    let programs = (0..r.u32())
        .map(|_| {
            let (program, code) = (r.account(), r.account());
            [(program.0, Account { executable: true, ..program.1 }), code]
        })
        .collect();
    let events = (0..r.u32())
        .map(|_| match r.u8() {
            1 => {
                let (key, account) = r.account();
                Event::Set(key, account)
            }
            2 => {
                let (slot, unix_timestamp) = (r.u64(), r.u64() as i64);
                let clock = Clock { slot, epoch_start_timestamp, epoch, leader_schedule_epoch, unix_timestamp };
                let tx = transaction(r.bytes());
                let error = String::from_utf8(r.bytes().to_vec()).unwrap();
                let (units, fee, returned) = (r.u64(), r.u64(), r.bytes().to_vec());
                let logs = std::str::from_utf8(r.bytes()).unwrap().split('\n').map(String::from).collect();
                let _invoked = invoked(&mut r);
                let mut lamports = vec![];
                for _ in 0..r.u8() {
                    if r.u8() == 0 {
                        lamports.push((r.address(), r.u64()));
                    }
                }
                Event::Sent(Box::new(Sent { clock, tx, error, units, fee, returned, logs, _invoked, lamports }))
            }
            3 => Event::Read(r.address(), r.array()),
            tag => panic!("event {tag}"),
        })
        .collect();
    assert!(r.0.is_empty());
    Recording { programs, events }
}

/// litesvm and this `LiteSVM` take the same calls.
macro_rules! deploy {
    ($svm:expr, $recording:expr) => {
        for [(program, account), (programdata, code)] in &$recording.programs {
            $svm.add_program(*program, &code.data[45..]).expect("the program loads");
            $svm.set_account(*programdata, code.clone()).unwrap();
            $svm.set_account(*program, account.clone()).unwrap();
        }
    };
}

fn replay(mode: JitMode) {
    let recording = recording();
    let mut svm = LiteSVM::new().with_jit_mode(mode).with_blockhash_check(false);
    deploy!(svm, recording);
    let (mut transactions, mut units, mut checked) = (0, 0, 0);
    for event in recording.events {
        match event {
            Event::Set(key, account) => svm.set_account(key, account).unwrap(),
            Event::Sent(sent) => {
                svm.set_sysvar(&sent.clock);
                let name = format!("{mode:?}, slot {}, {}", sent.clock.slot, sent.tx.signatures[0]);
                let (result, meta) = match svm.send_transaction(sent.tx) {
                    Ok(meta) => (String::new(), meta),
                    Err(e) => (format!("{:?}", e.err), e.meta),
                };
                let result = result.strip_prefix("Builtin(").and_then(|e| e.strip_suffix(')')).unwrap_or(&result);
                assert_eq!(result, sent.error, "result: {name}");
                assert_eq!(meta.compute_units_consumed, sent.units, "compute units: {name}");
                assert_eq!(meta.fee, sent.fee, "fee: {name}");
                if sent.error.is_empty() {
                    assert_eq!(meta.return_data.data, sent.returned, "return data: {name}");
                }
                assert_eq!(program_lines(&meta.logs), program_lines(&sent.logs), "logs: {name}");
                for (key, lamports) in sent.lamports {
                    assert_eq!(svm.get_account(&key).map_or(0, |a| a.lamports), lamports, "lamports of {key}: {name}");
                }
                transactions += 1;
                units += sent.units;
            }
            Event::Read(key, hash) => {
                let a = svm.get_account(&key).unwrap_or_default();
                let now = Sha256::hash_slices(&[&a.lamports.to_le_bytes(), &a.owner.to_bytes(), &a.data]);
                assert_eq!(now, hash, "{mode:?}: {key} after {transactions} transactions");
                checked += 1;
            }
        }
    }
    assert!(transactions > 0 && checked > 0);
    println!("{mode:?}: {transactions} transactions, {units} compute units, {checked} accounts read from the chain");
}

/// The time of one simulation in ns (the best of three rounds of eight) and its compute units.
macro_rules! time {
    ($svm:expr, $tx:expr) => {{
        let units = $svm.simulate_transaction($tx.clone()).map_or(0, |ok| ok.meta.compute_units_consumed);
        let round = |_| {
            let start = std::time::Instant::now();
            for _ in 0..8 {
                std::hint::black_box($svm.simulate_transaction($tx.clone()).is_ok());
            }
            start.elapsed().as_nanos() as u64 / 8
        };
        ((0..3).map(round).min().unwrap(), units)
    }};
}

/// Every transaction at its place in the exchange's life, in litesvm and here. Signatures are not checked. Times count
/// where all three use the chain's compute units.
#[test]
fn speed_of_a_recorded_exchange_next_to_litesvm() {
    let recording = recording();
    let mut reference = litesvm::LiteSVM::new().with_sigverify(false).with_blockhash_check(false);
    let mut eager = LiteSVM::new().with_jit_mode(JitMode::Eager).with_sigverify(false).with_blockhash_check(false);
    let mut lazy = LiteSVM::new().with_jit_mode(JitMode::OnTheFly).with_sigverify(false).with_blockhash_check(false);
    deploy!(reference, recording);
    deploy!(eager, recording);
    deploy!(lazy, recording);
    let (mut times, mut units, mut other) = (vec![], 0, 0);
    for event in recording.events {
        match event {
            Event::Set(key, account) => {
                reference.set_account(key, account.clone()).unwrap();
                eager.set_account(key, account.clone()).unwrap();
                lazy.set_account(key, account).unwrap();
            }
            Event::Sent(sent) => {
                reference.set_sysvar(&sent.clock);
                eager.set_sysvar(&sent.clock);
                lazy.set_sysvar(&sent.clock);
                let now = [time!(reference, sent.tx), time!(eager, sent.tx), time!(lazy, sent.tx)];
                if now.iter().all(|t| t.1 == sent.units) {
                    times.push(now.map(|t| t.0));
                    units += sent.units;
                } else {
                    other += 1;
                }
                let _ = eager.send_transaction(sent.tx.clone());
                let _ = lazy.send_transaction(sent.tx);
                // all go on from the same accounts
                for (key, _) in sent.lamports {
                    reference.set_account(key, eager.get_account(&key).unwrap_or_default()).unwrap();
                }
            }
            Event::Read(..) => {}
        }
    }
    let n = times.len();
    assert!(n > 0);
    println!("{n} transactions of {} compute units on average ({other} left out)", units / n as u64);
    for (i, name) in ["litesvm", "eager", "lazy"].into_iter().enumerate() {
        let mut each: Vec<u64> = times.iter().map(|t| t[i]).collect();
        each.sort();
        let (sum, base): (u64, u64) = (each.iter().sum(), times.iter().map(|t| t[0]).sum());
        println!(
            "{name:8} mean {:6} ns, median {:6} ns, p99 {:6} ns, {:.2} x litesvm",
            sum / n as u64,
            each[n / 2],
            each[n * 99 / 100],
            base as f64 / sum as f64
        );
    }
}

#[test]
fn a_recorded_exchange_replays_as_on_the_chain_eager() {
    replay(JitMode::Eager);
}

#[test]
fn a_recorded_exchange_replays_as_on_the_chain_on_the_fly() {
    replay(JitMode::OnTheFly);
}
