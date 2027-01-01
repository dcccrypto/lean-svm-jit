//! Four ways to run the same program on the same memory: the sbpf interpreter and three JIT set-ups.
use lean_svm_jit::jit::{ExitCode, JitContext, JitMode, JitProgram, JitRegion};
use lean_svm_jit::sbpf as lsb;
use lean_svm_jit::sbpf_jit::{
    small_tlb_bucket, tlb_bucket, SbpfCompileConfig, SbpfCompiledProgram, SbpfExitCode,
    SbpfJitContext, TlbEntry,
};
use solana_sbpf::{
    ebpf,
    elf::Executable,
    error::{EbpfError, ProgramResult},
    memory_region::{MemoryMapping, MemoryRegion},
    program::{BuiltinProgram, FunctionRegistry, SBPFVersion},
    verifier::RequisiteVerifier,
    vm::{CallFrame, Config, ContextObject, EbpfVm, ExecutionMode},
};
use std::sync::Arc;

pub const RO0: u64 = 0;
pub const TEXT: u64 = 0x1_0000_0000;
pub const STACK: u64 = 0x2_0000_0000;
pub const HEAP: u64 = 0x3_0000_0000;
pub const INPUT: u64 = 0x4_0000_0000;
const CANARY: usize = 256;

#[derive(Clone)]
pub struct Region {
    pub va: u64,
    buf: Vec<u8>,
    len: usize,
    pub w: bool,
    ext: usize, // the bytes live in somebody else's buffer
    pub gap: bool, // frames of 4096 with holes of 4096 between them
}
impl Region {
    pub fn new(va: u64, data: &[u8], w: bool) -> Self {
        let mut buf = vec![0xC7u8; data.len() + 2 * CANARY];
        buf[CANARY..CANARY + data.len()].copy_from_slice(data);
        Self { va, buf, len: data.len(), w, ext: 0, gap: false }
    }
    pub fn borrowed(va: u64, at: *mut u8, len: usize, w: bool) -> Self { Self { va, buf: vec![], len, w, ext: at as usize, gap: false } }
    pub fn data(&self) -> &[u8] { if self.ext != 0 { return unsafe { std::slice::from_raw_parts(self.ext as *const u8, self.len) } } &self.buf[CANARY..CANARY + self.len] }
    pub fn ptr(&mut self) -> *mut u8 { if self.ext != 0 { return self.ext as *mut u8 } unsafe { self.buf.as_mut_ptr().add(CANARY) } }
    pub fn len(&self) -> usize { self.len }
    pub fn canary_ok(&self) -> bool {
        if self.ext != 0 { return true }
        self.buf[..CANARY].iter().all(|&b| b == 0xC7) && self.buf[CANARY + self.len..].iter().all(|&b| b == 0xC7)
    }
}
pub type Mem = Vec<Region>; // 0 rodata, 1 stack, 2 heap, 3.. input

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Out { Ok, Ooc, Div, Access, Depth, Callx, Overrun, Sys, Unsup, Other }

#[derive(Clone, Debug)]
pub struct Res {
    pub out: Out,
    pub r0: u64,
    pub cu: u64,
    pub sys: Vec<[u64; 7]>,
    pub note: String,
}

#[derive(Clone)]
pub struct Case {
    pub ver: u8,
    pub text: Vec<u8>, // calls are pc-relative with src = 1 here
    pub entry: usize,
    pub regs: [u64; 10],
    pub cu: u64,
    pub mem: Mem,
}

pub const NSYS: usize = 44;
pub const SYS: [&[u8]; NSYS] = [b"s_mix", b"s_put", b"s_cost", b"sol_memcpy_", b"sol_memmove_", b"sol_memset_", b"sol_memcmp_", b"abort", b"sol_panic_", b"sol_log_", b"sol_log_64_", b"sol_log_pubkey", b"sol_log_compute_units_", b"sol_log_data", b"sol_sha256", b"sol_keccak256", b"sol_blake3", b"sol_secp256k1_recover", b"sol_create_program_address", b"sol_try_find_program_address", b"sol_get_clock_sysvar", b"sol_get_rent_sysvar", b"sol_get_epoch_schedule_sysvar", b"sol_get_last_restart_slot", b"sol_get_sysvar", b"sol_get_epoch_stake", b"sol_invoke_signed_c", b"sol_invoke_signed_rust", b"sol_set_return_data", b"sol_get_return_data", b"sol_get_stack_height", b"sol_get_processed_sibling_instruction", b"sol_alloc_free_", b"sol_curve_validate_point", b"sol_curve_group_op", b"sol_curve_multiscalar_mul", b"sol_curve_pairing_map", b"sol_alt_bn128_group_op", b"sol_alt_bn128_compression", b"sol_poseidon", b"sol_big_mod_exp", b"sol_remaining_compute_units", b"sol_get_fees_sysvar", b"sol_get_epoch_rewards_sysvar"];
static HASHES: std::sync::OnceLock<Vec<u32>> = std::sync::OnceLock::new();
fn hashes() -> &'static Vec<u32> { HASHES.get_or_init(|| SYS.iter().map(|n| ebpf::hash_symbol_name(n)).collect()) }
pub fn sys_hash(i: usize) -> u32 { hashes()[i] }
fn is_sys_hash(h: u32) -> bool { hashes().contains(&h) }
fn sys_index(h: u64) -> Option<usize> { hashes().iter().position(|&x| x as u64 == h) }

fn find(mem: &mut Mem, va: u64, n: u64, w: bool) -> Option<*mut u8> {
    for r in mem.iter_mut() {
        if r.gap && va >= r.va && va - r.va < 2 * r.len as u64 {
            let o = va - r.va;
            if o & 4096 != 0 || (o & 4095) + n > 4096 { return None; }
            return Some(unsafe { r.ptr().add(((o >> 13 << 12) | (o & 4095)) as usize) });
        }
    }
    for r in mem.iter_mut() {
        if va >= r.va && va - r.va < (r.len as u64).max(1) && (r.len as u64) - (va - r.va) >= n && (!w || r.w) {
            return Some(unsafe { r.ptr().add((va - r.va) as usize) });
        }
    }
    None
}
fn mix(a: &[u64; 5]) -> u64 {
    a.iter().fold(0x9E37u64, |h, &x| (h ^ x).wrapping_mul(0x100000001b3).rotate_left(23))
}
/// The three syscalls. `Err` ends the program; the budget is then as it was left.
fn syscall(i: usize, a: [u64; 5], cu: &mut u64, mem: &mut Mem, log: &mut Vec<[u64; 7]>) -> Result<u64, ()> {
    log.push([i as u64, a[0], a[1], a[2], a[3], a[4], *cu]);
    let take = |cu: &mut u64, n: u64| { if *cu < n { *cu = 0; Err(()) } else { *cu -= n; Ok(()) } };
    match i {
        0 => { take(cu, 3)?; Ok(mix(&a)) }
        1 => {
            take(cu, 10)?;
            let p = find(mem, a[0], 16, true).ok_or(())?;
            let h = mix(&a);
            unsafe { (p as *mut [u64; 2]).write_unaligned([h, !h]) };
            Ok(0)
        }
        2 => { take(cu, a[0] & 0xff)?; Ok(*cu) }
        // memcpy, memmove, memset, memcmp as on chain, apart from the price
        3..=6 => {
            take(cu, 10)?;
            let n = a[2];
            if n == 0 { return Ok(0); }
            let p = find(mem, a[0], n, i != 6).ok_or(())?;
            if i == 5 { unsafe { std::ptr::write_bytes(p, a[1] as u8, n as usize) }; return Ok(0); }
            let q = find(mem, a[1], n, false).ok_or(())?;
            if i == 6 {
                let (x, y) = unsafe { (std::slice::from_raw_parts(p, n as usize), std::slice::from_raw_parts(q, n as usize)) };
                let v = x.iter().zip(y).find(|(x, y)| x != y).map_or(0, |(x, y)| *x as i32 - *y as i32);
                let r = find(mem, a[3], 4, true).ok_or(())?;
                unsafe { (r as *mut i32).write_unaligned(v) };
            } else { unsafe { std::ptr::copy(q, p, n as usize) } }
            Ok(0)
        }
        7 | 8 => Err(()),
        _ => { take(cu, 100)?; Ok(if a[1] & 7 == 7 { 1 } else { 0 }) }
    }
}

// ---------------------------------------------------------------- reference: solana-sbpf interpreter
pub struct RefCtx { cu: u64, map: MemoryMapping, mem: *mut Mem, log: Vec<[u64; 7]> }
impl ContextObject for RefCtx {
    fn consume(&mut self, n: u64) { self.cu = self.cu.saturating_sub(n) }
    fn get_remaining(&self) -> u64 { self.cu }
    fn active_mapping_ptr(&mut self) -> std::ptr::NonNull<MemoryMapping> { std::ptr::NonNull::from_ref(&self.map) }
}
macro_rules! sysfn { ($n:ident, $i:expr) => {
    solana_sbpf::declare_builtin_function!(
        /// A test syscall.
        $n,
        fn rust(c: &mut RefCtx, a: u64, b: u64, d: u64, e: u64, f: u64,) -> Result<u64, Box<dyn std::error::Error>> {
            let mem = unsafe { &mut *c.mem };
            syscall($i, [a, b, d, e, f], &mut c.cu, mem, &mut c.log).map_err(|_| "sys".into())
        }
    );
} }
sysfn!(S0, 0); sysfn!(S1, 1); sysfn!(S2, 2); sysfn!(S3, 3); sysfn!(S4, 4); sysfn!(S5, 5); sysfn!(S6, 6); sysfn!(S7, 7); sysfn!(S8, 8); sysfn!(S9, 9); sysfn!(S10, 10); sysfn!(S11, 11); sysfn!(S12, 12); sysfn!(S13, 13); sysfn!(S14, 14); sysfn!(S15, 15); sysfn!(S16, 16); sysfn!(S17, 17); sysfn!(S18, 18); sysfn!(S19, 19); sysfn!(S20, 20); sysfn!(S21, 21); sysfn!(S22, 22); sysfn!(S23, 23); sysfn!(S24, 24); sysfn!(S25, 25); sysfn!(S26, 26); sysfn!(S27, 27); sysfn!(S28, 28); sysfn!(S29, 29); sysfn!(S30, 30); sysfn!(S31, 31); sysfn!(S32, 32); sysfn!(S33, 33); sysfn!(S34, 34); sysfn!(S35, 35); sysfn!(S36, 36); sysfn!(S37, 37); sysfn!(S38, 38); sysfn!(S39, 39); sysfn!(S40, 40); sysfn!(S41, 41); sysfn!(S42, 42); sysfn!(S43, 43);

pub fn version(v: u8) -> (SBPFVersion, lsb::Version) {
    match v {
        0 => (SBPFVersion::V0, lsb::Version::V0),
        1 => (SBPFVersion::V1, lsb::Version::V1),
        2 => (SBPFVersion::V2, lsb::Version::V2),
        3 => (SBPFVersion::V3, lsb::Version::V3),
        _ => (SBPFVersion::V4, lsb::Version::V4),
    }
}
fn key_of(pc: usize) -> u32 { ebpf::hash_symbol_name(&(pc as u64).to_le_bytes()) }
/// v0..v2 name a callee by the hash of its pc.
fn hashed(c: &Case) -> (Vec<u8>, Vec<(u32, usize)>) {
    let (mut t, mut fns) = (c.text.clone(), vec![]);
    if c.ver >= 3 { return (t, fns); }
    let n = t.len() / 8;
    let mut pc = 0;
    while pc < n {
        let i = &mut t[pc * 8..pc * 8 + 8];
        if i[0] == 0x18 && c.ver != 2 { pc += 2; continue; }
        if i[0] == 0x85 && i[1] >> 4 == 1 {
            let tgt = (pc as i64 + 1 + i32::from_le_bytes(i[4..8].try_into().unwrap()) as i64) as usize;
            i[1] &= 0x0f;
            i[4..8].copy_from_slice(&key_of(tgt).to_le_bytes());
            fns.push((key_of(tgt), tgt));
        }
        pc += 1;
    }
    (t, fns)
}

pub fn reference(c: &Case, mem: &mut Mem, gaps: bool) -> Result<Res, String> {
    let (sv, _) = version(c.ver);
    let cfg = Config {
        enable_stack_frame_gaps: gaps,
        aligned_memory_mapping: false,
        enabled_sbpf_versions: SBPFVersion::V0..=SBPFVersion::V4,
        ..Config::default()
    };
    let mut l = BuiltinProgram::new_loader(cfg.clone());
    l.register_definition::<S0>(std::str::from_utf8(SYS[0]).unwrap()).unwrap();
    l.register_definition::<S1>(std::str::from_utf8(SYS[1]).unwrap()).unwrap();
    l.register_definition::<S2>(std::str::from_utf8(SYS[2]).unwrap()).unwrap();
    l.register_definition::<S3>(std::str::from_utf8(SYS[3]).unwrap()).unwrap();
    l.register_definition::<S4>(std::str::from_utf8(SYS[4]).unwrap()).unwrap();
    l.register_definition::<S5>(std::str::from_utf8(SYS[5]).unwrap()).unwrap();
    l.register_definition::<S6>(std::str::from_utf8(SYS[6]).unwrap()).unwrap();
    l.register_definition::<S7>(std::str::from_utf8(SYS[7]).unwrap()).unwrap();
    l.register_definition::<S8>(std::str::from_utf8(SYS[8]).unwrap()).unwrap();
    l.register_definition::<S9>(std::str::from_utf8(SYS[9]).unwrap()).unwrap();
    l.register_definition::<S10>(std::str::from_utf8(SYS[10]).unwrap()).unwrap();
    l.register_definition::<S11>(std::str::from_utf8(SYS[11]).unwrap()).unwrap();
    l.register_definition::<S12>(std::str::from_utf8(SYS[12]).unwrap()).unwrap();
    l.register_definition::<S13>(std::str::from_utf8(SYS[13]).unwrap()).unwrap();
    l.register_definition::<S14>(std::str::from_utf8(SYS[14]).unwrap()).unwrap();
    l.register_definition::<S15>(std::str::from_utf8(SYS[15]).unwrap()).unwrap();
    l.register_definition::<S16>(std::str::from_utf8(SYS[16]).unwrap()).unwrap();
    l.register_definition::<S17>(std::str::from_utf8(SYS[17]).unwrap()).unwrap();
    l.register_definition::<S18>(std::str::from_utf8(SYS[18]).unwrap()).unwrap();
    l.register_definition::<S19>(std::str::from_utf8(SYS[19]).unwrap()).unwrap();
    l.register_definition::<S20>(std::str::from_utf8(SYS[20]).unwrap()).unwrap();
    l.register_definition::<S21>(std::str::from_utf8(SYS[21]).unwrap()).unwrap();
    l.register_definition::<S22>(std::str::from_utf8(SYS[22]).unwrap()).unwrap();
    l.register_definition::<S23>(std::str::from_utf8(SYS[23]).unwrap()).unwrap();
    l.register_definition::<S24>(std::str::from_utf8(SYS[24]).unwrap()).unwrap();
    l.register_definition::<S25>(std::str::from_utf8(SYS[25]).unwrap()).unwrap();
    l.register_definition::<S26>(std::str::from_utf8(SYS[26]).unwrap()).unwrap();
    l.register_definition::<S27>(std::str::from_utf8(SYS[27]).unwrap()).unwrap();
    l.register_definition::<S28>(std::str::from_utf8(SYS[28]).unwrap()).unwrap();
    l.register_definition::<S29>(std::str::from_utf8(SYS[29]).unwrap()).unwrap();
    l.register_definition::<S30>(std::str::from_utf8(SYS[30]).unwrap()).unwrap();
    l.register_definition::<S31>(std::str::from_utf8(SYS[31]).unwrap()).unwrap();
    l.register_definition::<S32>(std::str::from_utf8(SYS[32]).unwrap()).unwrap();
    l.register_definition::<S33>(std::str::from_utf8(SYS[33]).unwrap()).unwrap();
    l.register_definition::<S34>(std::str::from_utf8(SYS[34]).unwrap()).unwrap();
    l.register_definition::<S35>(std::str::from_utf8(SYS[35]).unwrap()).unwrap();
    l.register_definition::<S36>(std::str::from_utf8(SYS[36]).unwrap()).unwrap();
    l.register_definition::<S37>(std::str::from_utf8(SYS[37]).unwrap()).unwrap();
    l.register_definition::<S38>(std::str::from_utf8(SYS[38]).unwrap()).unwrap();
    l.register_definition::<S39>(std::str::from_utf8(SYS[39]).unwrap()).unwrap();
    l.register_definition::<S40>(std::str::from_utf8(SYS[40]).unwrap()).unwrap();
    l.register_definition::<S41>(std::str::from_utf8(SYS[41]).unwrap()).unwrap();
    l.register_definition::<S42>(std::str::from_utf8(SYS[42]).unwrap()).unwrap();
    l.register_definition::<S43>(std::str::from_utf8(SYS[43]).unwrap()).unwrap();
    let l = Arc::new(l);
    let (text, fns) = hashed(c);
    let mut reg = FunctionRegistry::<usize>::default();
    reg.register_function(ebpf::hash_symbol_name(b"entrypoint"), *b"entrypoint", c.entry).map_err(|e| e.to_string())?;
    for (k, pc) in fns {
        reg.register_function(k, format!("f{pc}"), pc).map_err(|e| e.to_string())?;
    }
    let exe = Executable::<RefCtx>::new_from_text_bytes(&text, l.clone(), sv, reg).map_err(|e| e.to_string())?;
    exe.verify::<RequisiteVerifier>().map_err(|e| e.to_string())?;
    let gap = gaps && sv.stack_frame_gaps();
    mem[1].gap = gap;
    let regs: Vec<MemoryRegion> = mem.iter_mut().map(|r| {
        let s = std::ptr::slice_from_raw_parts_mut(r.ptr(), r.len);
        if r.va == STACK && gap { MemoryRegion::new_gapped(s, r.va, 4096) }
        else if r.w { MemoryRegion::new(s, r.va) }
        else { MemoryRegion::new(s as *const [u8], r.va) }
    }).collect();
    let map = unsafe { MemoryMapping::new(regs, &cfg, sv) }.map_err(|e| format!("map {e:?}"))?;
    let mut ctx = RefCtx { cu: c.cu, map, mem, log: vec![] };
    let mut frames = vec![CallFrame::default(); 64];
    let (r, note) = {
        let mut vm = EbpfVm::new(l, sv, &mut ctx, 64 * 4096);
        vm.registers[..10].copy_from_slice(&c.regs);
        let (_, r) = vm.execute_program(&exe, &mut ExecutionMode::Interpreted, &mut frames);
        (r, String::new())
    };
    let (out, r0, note) = match r {
        ProgramResult::Ok(v) => (Out::Ok, v, note),
        ProgramResult::Err(e) => (match &e {
            EbpfError::ExceededMaxInstructions => Out::Ooc,
            EbpfError::DivideByZero | EbpfError::DivideOverflow => Out::Div,
            EbpfError::AccessViolation(..) | EbpfError::StackAccessViolation(..) => Out::Access,
            EbpfError::CallDepthExceeded => Out::Depth,
            EbpfError::CallOutsideTextSegment => Out::Callx,
            EbpfError::ExecutionOverrun => Out::Overrun,
            EbpfError::SyscallError(_) => Out::Sys,
            EbpfError::UnsupportedInstruction => Out::Unsup,
            _ => Out::Other,
        }, 0, format!("{e}")),
    };
    Ok(Res { out, r0, cu: ctx.cu, sys: ctx.log, note })
}

// ---------------------------------------------------------------- sbpf_jit.rs
struct Side { mem: *mut Mem, log: Vec<[u64; 7]>, cow: bool }

unsafe extern "C" fn tramp_b(p: u64) -> u32 {
    let ctx = &mut *(p as *mut SbpfJitContext);
    let side = &mut *(ctx.user_data as *mut Side);
    let mem = &mut *side.mem;
    match ctx.cb_kind {
        0 => {
            let Some(i) = sys_index(ctx.syscall_or_op) else {
                ctx.exit_code = SbpfExitCode::UnsupportedInstruction as u32;
                return 1;
            };
            let mut cu = ctx.cu_remaining.max(0) as u64;
            let a = [ctx.regs[1], ctx.regs[2], ctx.regs[3], ctx.regs[4], ctx.regs[5]];
            let r = syscall(i, a, &mut cu, mem, &mut side.log);
            ctx.cu_remaining = cu as i64;
            match r {
                Ok(v) => { ctx.regs[0] = v; 0 }
                Err(()) => { ctx.exit_code = SbpfExitCode::SyscallError as u32; 1 }
            }
        }
        k => {
            let (va, store, n) = (ctx.slow_mem_addr, (ctx.syscall_or_op >> 8) & 1 != 0, ctx.syscall_or_op & 0xff);
            if k == 2 {
                for r in mem.iter_mut() {
                    if r.len == 0 || va < r.va || va - r.va >= r.len as u64 || (r.len as u64) - (va - r.va) < n { continue; }
                    if store && !r.w { break; }
                    let e = TlbEntry { vaddr: r.va, read_len: r.len as u64, write_len: if r.w && (store || !side.cow) { r.len as u64 } else { 0 }, host_ptr: r.ptr() as u64 };
                    if va >> 32 >= 4 {
                        ctx.tlb[tlb_bucket(va)] = e;
                        ctx.small_tlb[small_tlb_bucket(va)] = e;
                    }
                    ctx.slow_mem_val = e.host_ptr + (va - r.va);
                    return 0;
                }
                ctx.exit_code = SbpfExitCode::ResolveMemFault as u32;
                return 1;
            }
            match find(mem, va, n, store) {
                Some(q) => {
                    let mut b = ctx.slow_mem_val.to_le_bytes();
                    if store { std::ptr::copy_nonoverlapping(b.as_ptr(), q, n as usize) }
                    else { b = [0; 8]; std::ptr::copy_nonoverlapping(q, b.as_mut_ptr(), n as usize); ctx.slow_mem_val = u64::from_le_bytes(b) }
                    0
                }
                None => { ctx.exit_code = SbpfExitCode::AccessViolation as u32; 1 }
            }
        }
    }
}

pub fn compile_b(c: &Case, lazy: bool, tagged: bool) -> Result<(SbpfCompiledProgram, Vec<u8>, Vec<(u32, usize)>), String> {
    let (_, lv) = version(c.ver);
    let cfg = SbpfCompileConfig { version: lv, text_vaddr: TEXT, max_call_depth: 64, stack_frame_size: 4096, validate_on_compile: false };
    let is_sys = |h: u32| is_sys_hash(h);
    if tagged {
        return SbpfCompiledProgram::compile_borrowed_tagged_calls(cfg, &c.text, c.entry, lazy, &is_sys)
            .map(|p| (p, c.text.clone(), vec![])).map_err(|e| format!("{e:?}"));
    }
    let (text, fns) = hashed(c);
    let li = |h: u32| fns.iter().find(|f| f.0 == h).map(|f| f.1);
    SbpfCompiledProgram::compile_borrowed_with_mode(cfg, &text, c.entry, lazy, &is_sys, &li)
        .map(|p| (p, text.clone(), fns.clone())).map_err(|e| format!("{e:?}"))
}

/// `cow`: a page that was only read is not writable until the first store asks for it.
pub fn run_b(c: &Case, prog: &(SbpfCompiledProgram, Vec<u8>, Vec<(u32, usize)>), mem: &mut Mem, cow: bool) -> Res {
    let (p, text, fns) = prog;
    let is_sys = |h: u32| is_sys_hash(h);
    let li = |h: u32| fns.iter().find(|f| f.0 == h).map(|f| f.1);
    let mut regs = [0u64; 11];
    regs[..10].copy_from_slice(&c.regs);
    regs[10] = if matches!(c.ver, 1 | 2) { STACK + 64 * 4096 } else { STACK + 4096 };
    let mut ctx = SbpfJitContext::new_for_invoke(c.cu as i64, 0, &regs);
    for r in mem.iter_mut().take(3) {
        if r.len == 0 { continue; }
        ctx.fixed_regions[(r.va >> 32) as usize] = TlbEntry {
            vaddr: r.va, read_len: r.len as u64, write_len: if r.w { r.len as u64 } else { 0 }, host_ptr: r.ptr() as u64,
        };
    }
    for (i, r) in mem.iter_mut().take(4).enumerate() {
        ctx.regions[i] = JitRegion { vaddr: r.va, len: r.len as u64, host_ptr: r.ptr() as u64, writable: r.w as u64 };
    }
    ctx.stack_bias = (mem[1].ptr() as u64).wrapping_sub(STACK);
    let mut side = Side { mem, log: vec![], cow };
    ctx.user_data = &mut side as *mut Side as *mut std::ffi::c_void;
    let rc = unsafe { p.run_with_text(&mut ctx, c.entry, text, &is_sys, &li, tramp_b) };
    let (out, note) = match rc {
        Err(t) => (Out::Other, format!("hardware trap {t:?}")),
        Ok(e) => (match e {
            SbpfExitCode::Ok => Out::Ok,
            SbpfExitCode::OutOfCompute => Out::Ooc,
            SbpfExitCode::DivideByZero | SbpfExitCode::DivideOverflow => Out::Div,
            SbpfExitCode::AccessViolation => Out::Access,
            SbpfExitCode::CallDepthExceeded => Out::Depth,
            SbpfExitCode::CallOutsideTextSegment => Out::Callx,
            SbpfExitCode::ExecutionOverrun => Out::Overrun,
            SbpfExitCode::SyscallError => Out::Sys,
            SbpfExitCode::UnsupportedInstruction | SbpfExitCode::InvalidInstruction => Out::Unsup,
            _ => Out::Other,
        }, format!("{e:?} at {}", ctx.next_pc)),
    };
    Res { out, r0: ctx.regs[0], cu: ctx.cu_remaining.max(0) as u64, sys: side.log, note }
}

#[cfg(target_arch = "aarch64")]
pub fn compile_arm(c: &Case, lazy: bool) -> Result<(lean_svm_jit::aarch64_jit::Aarch64CompiledProgram, Vec<u8>), String> {
    let (_, lv) = version(c.ver);
    let cfg = SbpfCompileConfig { version: lv, text_vaddr: TEXT, max_call_depth: 64, stack_frame_size: 4096, validate_on_compile: false };
    lean_svm_jit::aarch64_jit::Aarch64CompiledProgram::new(cfg, &c.text, c.entry, lazy, &is_sys_hash).map(|p| (p, c.text.clone())).map_err(|e| e.to_string())
}
#[cfg(target_arch = "aarch64")]
pub fn run_arm(c: &Case, prog: &(lean_svm_jit::aarch64_jit::Aarch64CompiledProgram, Vec<u8>), mem: &mut Mem, cow: bool) -> Res {
    let (p, text) = prog;
    let is_sys = |h: u32| is_sys_hash(h);
    let mut regs = [0u64; 11];
    regs[..10].copy_from_slice(&c.regs);
    regs[10] = if matches!(c.ver, 1 | 2) { STACK + 64 * 4096 } else { STACK + 4096 };
    let mut ctx = SbpfJitContext::new_for_invoke(c.cu as i64, 0, &regs);
    for r in mem.iter_mut().take(3) {
        if r.len == 0 { continue; }
        ctx.fixed_regions[(r.va >> 32) as usize] = TlbEntry {
            vaddr: r.va, read_len: r.len as u64, write_len: if r.w { r.len as u64 } else { 0 }, host_ptr: r.ptr() as u64,
        };
    }
    for (i, r) in mem.iter_mut().take(4).enumerate() {
        ctx.regions[i] = JitRegion { vaddr: r.va, len: r.len as u64, host_ptr: r.ptr() as u64, writable: r.w as u64 };
    }
    ctx.stack_bias = (mem[1].ptr() as u64).wrapping_sub(STACK);
    let mut side = Side { mem, log: vec![], cow };
    ctx.user_data = &mut side as *mut Side as *mut std::ffi::c_void;
    let rc = unsafe { p.run_with_text(&mut ctx, c.entry, text, &is_sys, tramp_b) };
    let (out, note) = match rc {
        Err(t) => (Out::Other, format!("hardware trap {t:?}")),
        Ok(e) => (match e {
            SbpfExitCode::Ok => Out::Ok,
            SbpfExitCode::OutOfCompute => Out::Ooc,
            SbpfExitCode::DivideByZero | SbpfExitCode::DivideOverflow => Out::Div,
            SbpfExitCode::AccessViolation => Out::Access,
            SbpfExitCode::CallDepthExceeded => Out::Depth,
            SbpfExitCode::CallOutsideTextSegment => Out::Callx,
            SbpfExitCode::ExecutionOverrun => Out::Overrun,
            SbpfExitCode::SyscallError => Out::Sys,
            SbpfExitCode::UnsupportedInstruction | SbpfExitCode::InvalidInstruction => Out::Unsup,
            _ => Out::Other,
        }, format!("{e:?} at {}", ctx.next_pc)),
    };
    Res { out, r0: ctx.regs[0], cu: ctx.cu_remaining.max(0) as u64, sys: side.log, note }
}

// ---------------------------------------------------------------- opt_jit.rs, the code under SvmEngine and LiteSVM
unsafe extern "C" fn tramp_c(p: u64) -> u32 {
    let ctx = &mut *(p as *mut JitContext);
    let side = &mut *(ctx.user_data as *mut Side);
    let Some(i) = sys_index(ctx.syscall_hash) else {
        ctx.exit_code = ExitCode::SyscallAbort as u32;
        return 1;
    };
    let mut cu = ctx.cu_remaining.max(0) as u64;
    let a = [ctx.regs[1], ctx.regs[2], ctx.regs[3], ctx.regs[4], ctx.regs[5]];
    let r = syscall(i, a, &mut cu, &mut *side.mem, &mut side.log);
    ctx.cu_remaining = cu as i64;
    match r {
        Ok(v) => { ctx.regs[0] = v; 0 }
        Err(()) => { ctx.exit_code = ExitCode::SyscallAbort as u32; 1 }
    }
}
pub fn compile_c(c: &Case, eager: bool) -> Result<JitProgram, String> {
    let (_, lv) = version(c.ver);
    let v = lsb::verify_program(lv, &c.text, c.entry).map_err(|e| format!("{e:?}"))?;
    JitProgram::new(v, vec![], 0, if eager { JitMode::Eager } else { JitMode::OnTheFly }).map_err(|e| e.to_string())
}
pub fn run_c(c: &Case, p: &JitProgram, mem: &mut Mem) -> Res {
    let mut ctx = JitContext::default();
    ctx.cu_remaining = c.cu as i64;
    ctx.regs[..10].copy_from_slice(&c.regs);
    ctx.regs[10] = if matches!(c.ver, 1 | 2) { STACK + 64 * 4096 } else { STACK + 4096 };
    for (i, k) in [1usize, 3, 2, 0].into_iter().enumerate() {
        let r = &mut mem[k];
        ctx.regions[i] = JitRegion { vaddr: r.va, len: r.len as u64, host_ptr: r.ptr() as u64, writable: r.w as u64 };
    }
    ctx.stack_bias = ctx.regions[0].host_ptr.wrapping_sub(STACK);
    let mut side = Side { mem, log: vec![], cow: false };
    ctx.user_data = &mut side as *mut Side as *mut std::ffi::c_void;
    let rc = unsafe { p.run(&mut ctx, tramp_c) };
    let (out, note) = match rc {
        Err(t) => (Out::Other, format!("hardware trap {t:?}")),
        Ok(e) => (out_c(e), format!("{e:?}")),
    };
    Res { out, r0: ctx.regs[0], cu: ctx.cu_remaining.max(0) as u64, sys: side.log, note }
}
fn out_c(e: ExitCode) -> Out {
    match e {
            ExitCode::Ok => Out::Ok,
            ExitCode::OutOfCompute => Out::Ooc,
            ExitCode::DivByZeroOrOverflow => Out::Div,
            ExitCode::AccessViolation => Out::Access,
            ExitCode::CallDepthExceeded => Out::Depth,
            ExitCode::InvalidCallTarget => Out::Callx,
            ExitCode::ExecutionOverrun => Out::Overrun,
            ExitCode::SyscallAbort => Out::Sys,
    }
}

/// The two batch caches: many programs, one code arena. `id` names the program, `epoch` its version.
use lean_svm_jit::opt_jit::{FixedBatchConfig, FixedBatchJitCache, ReplayBatchCache, ReplayBatchConfig};
pub struct Caches { pub replay: ReplayBatchCache, pub fixed: FixedBatchJitCache, slots: std::collections::HashMap<(u8, u64), (usize, lsb::VerifiedProgram)> }
impl Caches {
    pub fn new(arena: usize, pcs: usize) -> Self {
        Self {
            replay: ReplayBatchCache::new(ReplayBatchConfig { code_arena_bytes: arena, max_backpatches_per_program: 64, ..Default::default() }).unwrap(),
            fixed: FixedBatchJitCache::new(FixedBatchConfig { code_arena_bytes: arena, max_programs: 4, pc_table_pool_slots: pcs, dirty_pool_cap: 256, backpatch_pool_cap: 256, ..Default::default() }).unwrap(),
            slots: Default::default(),
        }
    }
    pub fn run(&mut self, c: &Case, id: u8, epoch: u64, fixed: bool) -> Result<(Res, Mem), String> {
        let pid = [id; 32];
        if !self.slots.contains_key(&(id, epoch)) {
            let v = || lsb::verify_program(version(c.ver).1, &c.text, c.entry).map_err(|e| format!("{e:?}"));
            let slot = self.replay.register_verified(pid, v()?, c.mem[0].data().to_vec(), c.mem[0].va);
            self.slots.retain(|k, _| k.0 != id);
            self.slots.insert((id, epoch), (slot, v()?));
        }
        let (slot, prog) = &self.slots[&(id, epoch)];
        let n = c.mem[3].len();
        let st = 64 * if c.ver == 0 { 8192 } else { 4096 };
        let (ib, sb, hb) = if fixed { let r = &mut self.fixed; (bx(&mut r.input_buf), bx(&mut r.stack_buf), bx(&mut r.heap_buf)) } else { let r = &mut self.replay; (bx(&mut r.input_buf), bx(&mut r.stack_buf), bx(&mut r.heap_buf)) };
        ib[..n].copy_from_slice(c.mem[3].data());
        let mut mem: Mem = vec![c.mem[0].clone(), Region::borrowed(STACK, sb.as_mut_ptr(), st, true), Region::borrowed(HEAP, hb.as_mut_ptr(), hb.len(), true), Region::borrowed(INPUT, ib.as_mut_ptr(), n, true)];
        let mut side = Side { mem: &mut mem, log: vec![], cow: false };
        let ud = &mut side as *mut Side as *mut std::ffi::c_void;
        let (rc, ctx) = if fixed {
            let ro = c.mem[0].data();
            (unsafe { self.fixed.execute_borrowed_tx(&pid, epoch, prog, ro, c.mem[0].va, c.cu as i64, n, tramp_c, ud) }.map_err(|e| format!("{e:?}")), &self.fixed.ctx)
        } else {
            (unsafe { self.replay.execute_tx(*slot, c.cu as i64, n, tramp_c, ud) }.map_err(|e| format!("{e:?}")), &self.replay.ctx)
        };
        let log = std::mem::take(&mut side.log);
        let (out, note) = match rc { Ok(e) => (out_c(e), format!("{e:?}")), Err(t) => (Out::Other, t) };
        let res = Res { out, r0: ctx.regs[0], cu: ctx.cu_remaining.max(0) as u64, sys: log, note };
        Ok((res, mem.iter().map(|r| Region::new(r.va, r.data(), r.w)).collect()))
    }
}
fn bx(v: &mut impl std::ops::DerefMut<Target = [u8]>) -> &mut [u8] { &mut *v }
