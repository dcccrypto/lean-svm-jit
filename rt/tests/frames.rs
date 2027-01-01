//! Frames of nested calls: where they are, and what an access just outside of one does.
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

fn call(v3: bool, pc: i32, target: i32) -> [u8; 8] {
    // v0 finds a relative call by its offset when the file is loaded, v3 by src = 1
    let _ = v3;
    insn(0x85, 0, 1, 0, target - pc - 1)
}

macro_rules! run {
    ($svm:expr, $elf:expr) => {{
        let mut svm = $svm;
        let (prog, state, payer) = (Address::new_from_array([0xAA; 32]), Address::new_from_array([0xBB; 32]), Keypair::new());
        svm.airdrop(&payer.pubkey(), 10_000_000_000).unwrap();
        svm.add_program(prog, $elf).expect("load");
        svm.set_account(state, Account { lamports: 10_000_000, data: vec![0; 16], owner: prog, executable: false, rent_epoch: 0 }).unwrap();
        let ix = Instruction { program_id: prog, accounts: vec![AccountMeta::new(state, false)], data: vec![] };
        let msg = Message::new_with_blockhash(&[ix], Some(&payer.pubkey()), &svm.latest_blockhash());
        let tx = VersionedTransaction::try_new(VersionedMessage::Legacy(msg), &[&payer]).unwrap();
        let r = match svm.send_transaction(tx) { Ok(m) => format!("ok, {} CU", m.compute_units_consumed), Err(e) => format!("{:?}", e.err) };
        format!("{r}, account {:x?}", svm.get_account(&state).unwrap().data)
    }};
}

fn all(name: &str, v3: bool, code: &[[u8; 8]]) -> Vec<String> {
    let text: Vec<u8> = code.concat();
    let elf = if v3 { build_sbpf_v3_elf(&text, &[]) } else { build_sbpf_v0_elf(&text, &[]) };
    let out = vec![run!(Ref::new(), &elf), run!(Jit::new().with_jit_mode(JitMode::Eager), &elf), run!(Jit::new().with_jit_mode(JitMode::OnTheFly), &elf)];
    println!("{name} v{}\n  litesvm 0.18.5   {}\n  jit eager        {}\n  jit on the fly   {}", if v3 { 3 } else { 0 }, out[0], out[1], out[2]);
    out
}

/// The caller keeps 7 in its frame, calls, and reads it back into the account. `at`: where the callee stores 0x22.
fn program(v3: bool, at: i16) -> Vec<[u8; 8]> {
    vec![
        insn(0xbf, 6, 1, 0, 0),        // r6 = input
        insn(0x7a, 10, 0, -8, 7),      // [r10 - 8] = 7
        call(v3, 2, 7),
        insn(0x79, 2, 10, -8, 0),      // r2 = [r10 - 8]
        insn(0x7b, 6, 2, 96, 0),       // account data = r2
        insn(0xb7, 0, 0, 0, 0),
        insn(0x95, 0, 0, 0, 0),
        insn(0x7a, 10, 0, at, 0x22),   // callee: [r10 + at] = 0x22
        insn(0x95, 0, 0, 0, 0),
    ]
}

#[test]
fn frames() {
    for (name, v3, at) in [("inside its frame", false, -8i16), ("8 bytes below its frame", false, -4104), ("inside", true, -8), ("8 bytes below", true, -4104)] {
        let o = all(name, v3, &program(v3, at));
        println!("  {}", if o[0] == o[1] && o[0] == o[2] { "same" } else { "DIFFERENT" });
    }
    // where the callee's frame is
    for v3 in [false, true] {
        let code = [insn(0xbf, 6, 1, 0, 0), call(v3, 1, 5), insn(0x7b, 6, 7, 96, 0), insn(0xb7, 0, 0, 0, 0), insn(0x95, 0, 0, 0, 0), insn(0xbf, 0, 10, 0, 0), insn(0x95, 0, 0, 0, 0)];
        let mut code = code.to_vec();
        code[2] = insn(0x7b, 6, 0, 96, 0);
        all("address of the callee's frame", v3, &code);
    }
}

/// A Rust program built by cargo-build-sbf; see src-of-bigframe.
#[test]
fn compiled() {
    let elf: &[u8] = include_bytes!("bigframe.so");
    println!("compiled program\n  litesvm 0.18.5   {}\n  jit eager        {}\n  jit on the fly   {}", run!(Ref::new(), elf), run!(Jit::new().with_jit_mode(JitMode::Eager), elf), run!(Jit::new().with_jit_mode(JitMode::OnTheFly), elf));
}
