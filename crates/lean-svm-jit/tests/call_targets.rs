//! `callx` to any instruction, next to litesvm: into the middle of a block, into `lddw`, to an address inside an
//! instruction, and out of the program.
#![cfg(feature = "litesvm-compat")]

use lean_svm_jit::{JitMode, LiteSVM};
use litesvm::LiteSVM as Reference;
use solana_address::Address;
use solana_instruction::Instruction;
use solana_keypair::Keypair;
use solana_message::Message;
use solana_signer::Signer;
use solana_transaction::Transaction;

/// A v0 program whose first instructions are replaced.
const V0: &[u8] = include_bytes!("../programs/spl_associated_token_account.so");

#[derive(Default)]
struct Asm(Vec<u8>);

impl Asm {
    fn op(&mut self, opcode: u8, dst: u8, src: u8, off: i16, imm: i32) {
        self.0.extend([opcode, dst | src << 4]);
        self.0.extend(off.to_le_bytes());
        self.0.extend(imm.to_le_bytes());
    }
    fn set(&mut self, dst: u8, value: u64) {
        self.op(0x18, dst, 0, 0, value as i32);
        self.op(0, 0, 0, 0, (value >> 32) as i32);
    }
    fn callx(&mut self, v3: bool, reg: u8) {
        if v3 {
            self.op(0x8d, reg, 0, 0, 0);
        } else {
            self.op(0x8d, 0, 0, 0, reg as i32);
        }
    }
}

fn word(at: usize, len: usize) -> usize {
    let mut bytes = [0; 8];
    bytes[..len].copy_from_slice(&V0[at..at + len]);
    u64::from_le_bytes(bytes) as usize
}

/// Address of the first instruction.
fn start(v3: bool) -> u64 {
    0x1_0000_0000 + if v3 { 0 } else { word(24, 8) as u64 }
}

fn elf(v3: bool, text: &[u8]) -> Vec<u8> {
    if !v3 {
        // address and offset are the same in this file
        let mut elf = V0.to_vec();
        elf[word(24, 8)..][..text.len()].copy_from_slice(text);
        return elf;
    }
    let mut elf = vec![0u8; 120];
    elf[..7].copy_from_slice(b"\x7fELF\x02\x01\x01");
    let size = text.len() as u64;
    for (at, v, n) in [
        (16, 3, 2), (18, 247, 2), (20, 1, 4), (24, start(v3), 8), (32, 64, 8), (48, 3, 4), (52, 64, 2), (54, 56, 2),
        (56, 1, 2), (64, 1, 4), (68, 1, 4), (72, 120, 8), (80, start(v3), 8), (88, start(v3), 8), (96, size, 8),
        (104, size, 8), (112, 8, 8),
    ] {
        elf[at..at + n].copy_from_slice(&u64::to_le_bytes(v)[..n]);
    }
    elf.extend(text);
    elf
}

/// litesvm's name for an error of this engine. Agave has one error for all the ways to stop a program.
fn name_of(error: String) -> String {
    let stopped = ["InvalidCallTarget", "AccessViolation", "CallDepthExceeded", "OutOfCompute", "ExecutionOverrun"];
    if stopped.iter().any(|kind| error.starts_with(kind)) {
        return "InstructionError(1, ProgramFailedToComplete)".into();
    }
    format!("InstructionError(1, {error})")
}

/// The error, if there is one, and the units, on which litesvm and both modes agree.
/// `None` if they all refuse to load the program.
fn same(name: &str, elf: &[u8]) -> Option<(Option<String>, u64)> {
    let (id, payer) = (Address::new_unique(), Keypair::new());
    let limit = Instruction {
        program_id: Address::from_str_const("ComputeBudget111111111111111111111111111111"),
        accounts: vec![],
        data: [vec![2], 3_000u32.to_le_bytes().to_vec()].concat(),
    };
    let run = Instruction { program_id: id, accounts: vec![], data: vec![] };
    let message = Message::new(&[limit, run], Some(&payer.pubkey()));
    let mut reference = Reference::new();
    let loads = reference.add_program(id, elf).is_ok();
    let expected = loads.then(|| {
        reference.airdrop(&payer.pubkey(), 1_000_000_000).unwrap();
        let tx = Transaction::new(&[&payer], message.clone(), reference.latest_blockhash());
        match reference.send_transaction(tx) {
            Ok(ok) => (None, ok.compute_units_consumed),
            Err(e) => (Some(format!("{:?}", e.err)), e.meta.compute_units_consumed),
        }
    });
    for mode in [JitMode::Eager, JitMode::OnTheFly] {
        let mut svm = LiteSVM::new().with_jit_mode(mode);
        let loads = svm.add_program(id, elf).is_ok();
        let now = loads.then(|| {
            svm.airdrop(&payer.pubkey(), 1_000_000_000).unwrap();
            let tx = Transaction::new(&[&payer], message.clone(), svm.latest_blockhash());
            match svm.send_transaction(tx) {
                Ok(ok) => (None, ok.compute_units_consumed),
                Err(e) => (Some(name_of(format!("{:?}", e.err))), e.meta.compute_units_consumed),
            }
        });
        assert_eq!(now, expected, "{name}, {mode:?}");
    }
    expected
}

#[test]
fn callx_reaches_every_instruction() {
    for v3 in [false, true] {
        for (target, inside, returns) in [
            (8, 0, true),       // the first instruction of a block
            (2, 0, true),       // the middle of one
            (3, 0, true),
            (3, 4, true),       // an address inside an instruction
            (5, 0, false),      // the second half of lddw
            (1 << 20, 0, false),
        ] {
            let mut p = Asm::default();
            p.op(0xb7, 6, 0, 0, 0);
            p.op(0xb7, 7, 0, 0, 1);
            p.op(0x07, 6, 0, 0, 1);
            p.op(0x07, 6, 0, 0, 2);
            p.set(9, 5);
            p.op(0x15, 6, 0, 1, 99);
            p.op(0x15, 7, 0, 2, 1); // the caller goes on behind the callee
            p.op(0xb7, 0, 0, 0, 0);
            p.op(0x95, 0, 0, 0, 0);
            p.op(0xb7, 7, 0, 0, 2);
            p.set(8, start(v3) + 8 * target + inside);
            p.callx(v3, 8);
            p.op(0xb7, 0, 0, 0, 0);
            p.op(0x95, 0, 0, 0, 0);
            let (error, _) = same(&format!("v3 {v3}, {target} + {inside}"), &elf(v3, &p.0)).unwrap();
            assert_eq!(error.is_none(), returns, "v3 {v3}, {target} + {inside}");
        }
    }
}

#[test]
fn random_programs_full_of_callx() {
    let mut state = 0x1234_5678_9abc_def0u64;
    let mut random = move |below: u64| {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        (state >> 20) % below
    };
    let (mut returned, mut stopped) = (0, 0);
    for round in 0..1_500 {
        let v3 = round % 2 == 0;
        let mut p = Asm::default();
        let slots = 12 + random(30);
        while (p.0.len() as u64) < 8 * slots {
            let at = p.0.len() as u64 / 8;
            match random(12) {
                0..=4 => p.op(0x07, 6 + random(2) as u8, 0, 0, random(100) as i32),
                5 => p.op(0xbf, 6, 7, 0, 0),
                6 => p.set(7, random(1 << 40)),
                7 => p.op(0x25, 6, 0, random(slots - at) as i16, random(300) as i32),
                8 => p.op(0x7b, 10, 6, -8, 0),
                9 => p.op(0x79, 7, 10, -8, 0),
                10 => {
                    let inside = if random(6) == 0 { random(8) } else { 0 };
                    p.set(8, start(v3) + 8 * random(slots + 1) + inside);
                    p.callx(v3, 8);
                }
                _ => {
                    p.op(0xbf, 0, 6, 0, 0);
                    p.op(0x57, 0, 0, 0, 0xFFFF);
                    p.op(0x95, 0, 0, 0, 0);
                }
            }
        }
        // whatever jumps or falls behind the end
        for _ in 0..3 {
            p.op(0xbf, 0, 6, 0, 0);
        }
        p.op(0x57, 0, 0, 0, 0xFFFF);
        p.op(0x95, 0, 0, 0, 0);
        match same(&format!("program {round}"), &elf(v3, &p.0)) {
            Some((None, _)) => returned += 1,
            Some((Some(e), _)) if e.contains("Custom(") => returned += 1,
            Some(_) => stopped += 1,
            None => {}
        }
    }
    println!("{returned} returned, {stopped} were stopped");
    assert!(returned > 500 && stopped > 100);
}
