//! Stack accesses in nested calls, sBPF v0 to v3: litesvm 0.18.5 (mainnet features) and this runtime.
use lean_svm_jit::{JitMode, LiteSVM as Jit};
use litesvm::LiteSVM as Ref;
use solana_account::Account;
use solana_address::Address;
use solana_instruction::{account_meta::AccountMeta, Instruction};
use solana_keypair::Keypair;
use solana_message::{Message, VersionedMessage};
use solana_signer::Signer;
use solana_transaction::versioned::VersionedTransaction;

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


const DATA_LEN: usize = 32;
const IX: i16 = (8 + 88 + DATA_LEN + 10240 + 8 + 8) as i16; // the instruction data in the input

/// main keeps 7 in its frame and calls `f(depth)`, which calls itself down to 0, each level keeping its depth in its
/// frame. The bottom does one access at `r10 + off`: 0 store, 1 load, 2 sol_memset_, 3 sol_memcpy_ from there.
fn text() -> Vec<u8> {
    let memset = lean_svm_jit::crypto::murmur3_32(b"sol_memset_") as i32;
    let memcpy = lean_svm_jit::crypto::murmur3_32(b"sol_memcpy_") as i32;
    let main = vec![
        insn(0xbf, 3, 1, 0, 0),
        insn(0x7a, 10, 0, -8, 7),
        insn(0x79, 1, 3, IX, 0),
        insn(0x79, 2, 3, IX + 8, 0),
        insn(0x79, 4, 3, IX + 16, 0),
        insn(0x79, 5, 3, IX + 24, 0),
        insn(0xbf, 6, 3, 0, 0),
        insn(0x85, 0, 1, 0, 4), // call f
        insn(0x79, 2, 10, -8, 0),
        insn(0x7b, 6, 2, 104, 0),
        insn(0xb7, 0, 0, 0, 0),
        insn(0x95, 0, 0, 0, 0),
    ];
    assert_eq!(main.len(), 12);
    let rec = vec![
        insn(0xbf, 6, 3, 0, 0),
        insn(0x07, 1, 0, 0, -1),
        insn(0x85, 0, 1, 0, -5), // call f (2 instructions of head, then these)
        insn(0x79, 4, 10, -8, 0),
        insn(0x79, 7, 6, 112, 0),
        insn(0x27, 7, 0, 0, 31),
        insn(0x0f, 7, 4, 0, 0),
        insn(0x7b, 6, 7, 112, 0),
        insn(0x95, 0, 0, 0, 0),
    ];
    let mut f = vec![insn(0x7b, 10, 1, -8, 0), insn(0x15, 1, 0, rec.len() as i16, 0)];
    f.extend(rec);
    let store = vec![insn(0x7a, 7, 0, 0, 0x22), insn(0x95, 0, 0, 0, 0)];
    let load = vec![insn(0x79, 8, 7, 0, 0), insn(0x7b, 3, 8, 96, 0), insn(0x95, 0, 0, 0, 0)];
    let set = vec![insn(0xbf, 1, 7, 0, 0), insn(0xb7, 2, 0, 0, 0x33), insn(0xbf, 3, 5, 0, 0), insn(0x85, 0, 0, 0, memset), insn(0x95, 0, 0, 0, 0)];
    let copy = vec![insn(0xbf, 1, 3, 0, 0), insn(0x07, 1, 0, 0, 120), insn(0xbf, 2, 7, 0, 0), insn(0xb7, 3, 0, 0, 8), insn(0x85, 0, 0, 0, memcpy), insn(0x95, 0, 0, 0, 0)];
    f.extend([insn(0xbf, 7, 10, 0, 0), insn(0x0f, 7, 2, 0, 0)]);
    f.push(insn(0x55, 4, 0, store.len() as i16, 0));
    f.extend(store);
    f.push(insn(0x55, 4, 0, load.len() as i16, 1));
    f.extend(load);
    f.push(insn(0x55, 4, 0, set.len() as i16, 2));
    f.extend(set);
    f.extend(copy);
    // the recursive call goes back to the first instruction of f
    let mut all: Vec<[u8; 8]> = main;
    all.extend(f);
    all[12 + 4] = insn(0x85, 0, 1, 0, -5);
    all.concat()
}

const PROG: Address = Address::new_from_array([0xAA; 32]);
const STATE: Address = Address::new_from_array([0xBB; 32]);

type Out = (String, Vec<u8>, u64);
macro_rules! call {
    ($svm:expr, $ixs:expr) => {{
        let svm = &mut $svm;
        let payer = Keypair::new_from_array([3; 32]);
        svm.expire_blockhash();
        svm.set_account(STATE, Account { lamports: 10_000_000, data: vec![0; DATA_LEN], owner: PROG, executable: false, rent_epoch: 0 }).unwrap();
        let msg = Message::new_with_blockhash($ixs, Some(&payer.pubkey()), &svm.latest_blockhash());
        let tx = VersionedTransaction::try_new(VersionedMessage::Legacy(msg), &[&payer]).unwrap();
        let (err, cu) = match svm.send_transaction(tx) {
            Ok(m) => (String::new(), m.compute_units_consumed),
            Err(e) => {
                let s = format!("{:?}", e.err);
                let s = s.strip_prefix("InstructionError(").and_then(|r| r.split_once(", ")).map_or(s.clone(), |(_, r)| r.strip_suffix(')').unwrap_or(r).to_string());
                (s, e.meta.compute_units_consumed)
            }
        };
        (err, svm.get_account(&STATE).unwrap().data, cu)
    }};
}

fn ix(depth: u64, off: i64, mode: u64, len: u64) -> Instruction {
    let data = [depth, off as u64, mode, len].iter().flat_map(|v| v.to_le_bytes()).collect();
    Instruction { program_id: PROG, accounts: vec![AccountMeta::new(STATE, false)], data }
}

struct Rng(u64);
impl Rng {
    fn n(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0.wrapping_mul(0x2545F4914F6CDD1D) >> 11
    }
}

#[test]
fn nested_frames_as_litesvm() {
    let mut total_wrong = 0;
    let text = text();
    for version in [0u32, 1, 2, 3] {
        // Before v3 a syscall needs a relocation, which these handmade files do not have: no syscall modes there.
        let mut code = text.clone();
        if version != 3 {
            for at in (0..code.len()).step_by(8) {
                if code[at] == 0x85 && code[at + 1] >> 4 == 0 {
                    code[at..at + 8].copy_from_slice(&insn(0xb7, 0, 0, 0, 0));
                }
            }
        }
        let mut elf = if version == 3 { build_sbpf_v3_elf(&code, &[]) } else { build_sbpf_v0_elf(&code, &[]) };
        if version != 3 {
            elf[48..52].copy_from_slice(&version.to_le_bytes());
        }
        let mut reference = Ref::new().with_feature_set(Ref::mainnet_feature_set());
        let payer = Keypair::new_from_array([3; 32]);
        reference.airdrop(&payer.pubkey(), 1_000_000_000_000).unwrap();
        let loaded = reference.add_program(PROG, &elf);
        let mut jit = [JitMode::Eager, JitMode::OnTheFly].map(|m| Jit::new().with_jit_mode(m));
        let mut jit_loaded = [false; 2];
        for (i, j) in jit.iter_mut().enumerate() {
            j.airdrop(&payer.pubkey(), 1_000_000_000_000).unwrap();
            jit_loaded[i] = j.add_program(PROG, &elf).is_ok();
        }
        if let Err(e) = loaded {
            println!("v{version}: litesvm refuses the program ({e:?}); here it loads: {jit_loaded:?}");
            continue;
        }
        let (mut n, mut ok, mut wrong, mut first) = (0u64, 0u64, 0u64, vec![]);
        let mut same = |ixs: Vec<Instruction>, what: String| {
            n += 1;
            let want: Out = call!(reference, &ixs);
            ok += want.0.is_empty() as u64;
            for (i, j) in jit.iter_mut().enumerate() {
                let mut here: Out = call!(*j, &ixs);
                // The drop-in engine names a fault otherwise than Agave; it did so before these changes.
                if ["SyscallAbort", "AccessViolation", "CallDepthExceeded"].contains(&here.0.as_str()) && want.0 == "ProgramFailedToComplete" {
                    here.0 = want.0.clone();
                }
                if here != want {
                    wrong += 1;
                    if first.len() < 8 {
                        first.push(format!("v{version} mode {i} {what}: litesvm {want:?} | here {here:?}"));
                    }
                }
            }
        };
        let depths = [0u64, 1, 2, 3, 4, 5, 10, 31, 61, 62, 63, 64, 70];
        for depth in depths {
            let mut offs: Vec<i64> = vec![];
            for k in -8i64..=8 {
                for d in [-4104i64, -4100, -4096, -8, -4, 0, 8] {
                    offs.push(k * 4096 + d);
                }
            }
            // the ends of the stack, seen from the frame of this depth
            let r10 = 4096 * (depth as i64 + 1);
            for d in [-16i64, -9, -8, -7, -1, 0, 1, 4096] {
                offs.push(0x40000 - r10 + d);
                offs.push(-r10 + d);
                offs.push(0x80000 - r10 + d);
            }
            for off in offs {
                for &mode in if version == 3 { &[0u64, 1, 3][..] } else { &[0u64, 1][..] } {
                    same(vec![ix(depth, off, mode, 8)], format!("depth {depth} off {off} mode {mode}"));
                }
                for &len in if version == 3 { &[1u64, 4096, 8192, 12345][..] } else { &[][..] } {
                    same(vec![ix(depth, off, 2, len)], format!("depth {depth} off {off} memset {len}"));
                }
            }
        }
        // A write far from the frame, then a read of the same place by the next instruction of the transaction.
        for (depth, off) in [(0u64, 100_000i64), (0, 200_000), (3, -4104), (0, 4096), (0, 0x40000 - 4096 - 8), (5, -20_000)] {
            same(vec![ix(depth, off, 0, 8), ix(depth, off, 1, 8)], format!("store then load, depth {depth} off {off}"));
        }
        let mut r = Rng(9 + version as u64);
        let end = std::time::Instant::now() + std::time::Duration::from_secs(8);
        while std::time::Instant::now() < end {
            let depth = r.n() % 66;
            let off = (r.n() % 600_000) as i64 - 300_000;
            let off = if r.n() % 2 == 0 { off & !7 } else { off };
            let (mode, len) = (r.n() % if version == 3 { 4 } else { 2 }, r.n() % 40_000);
            same(vec![ix(depth, off, mode, len)], format!("random depth {depth} off {off} mode {mode} len {len}"));
        }
        println!("v{version}: {n} transactions ({ok} succeed in litesvm), {wrong} differences over both modes");
        for f in &first {
            println!("DIFF {}", &f[..f.len().min(600)]);
        }
        total_wrong += wrong;
    }
    assert_eq!(total_wrong, 0);
}
