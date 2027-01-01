//! Lazy mode: a callee that leaves a loop for a target 256 or more slots after its start gets its frame rebuilt twice,
//! so the caller's r10 is 4096 too high after the return. Interpreter and eager mode are right.
//! The first helpers are copied from audit_r20_p0_regressions.rs.
#![allow(dead_code)]
use lean_svm_jit::sbpf::Version;
use lean_svm_jit::sbpf_jit::{
    CB_KIND_RESOLVE_ADDR, CB_KIND_SLOW_MEM, SbpfCompileConfig, SbpfCompiledProgram, SbpfExitCode,
    SbpfJitContext, TlbEntry, tlb_bucket,
};

const TEXT_VADDR: u64 = 0x1_0000_0000;
const MM_STACK_START: u64 = 0x2_0000_0000;
const MM_HEAP_START: u64 = 0x3_0000_0000;
const A1: u64 = 0x4_0000_0000;
const A2: u64 = 0x4_0010_0000;
const SLOW_VADDR: u64 = 0x4_0020_0000;

fn enc(opc: u8, dst: u8, src: u8, off: i16, imm: i32) -> u64 {
    let mut b = [0u8; 8];
    b[0] = opc;
    b[1] = (dst & 0x0F) | ((src & 0x0F) << 4);
    b[2..4].copy_from_slice(&off.to_le_bytes());
    b[4..8].copy_from_slice(&imm.to_le_bytes());
    u64::from_le_bytes(b)
}

fn enc_lddw(dst: u8, val: u64) -> [u64; 2] {
    [
        enc(0x18, dst, 0, 0, (val & 0xFFFF_FFFF) as u32 as i32),
        enc(0x00, 0, 0, 0, (val >> 32) as u32 as i32),
    ]
}

fn pack(insns: &[u64]) -> Vec<u8> {
    let mut out = Vec::with_capacity(insns.len() * 8);
    for &w in insns {
        out.extend_from_slice(&w.to_le_bytes());
    }
    out
}

fn default_cfg() -> SbpfCompileConfig {
    SbpfCompileConfig {
        version: Version::V0,
        text_vaddr: TEXT_VADDR,
        max_call_depth: 64,
        stack_frame_size: 4096,
        validate_on_compile: false,
    }
}

fn stack_len(cfg: SbpfCompileConfig) -> usize {
    cfg.stack_frame_size * cfg.max_call_depth
}

fn make_ctx(
    cfg: SbpfCompileConfig,
    cu: i64,
    mut regs: [u64; 11],
    stack: &mut [u8],
    a1: &mut [u8],
    a2: &mut [u8],
) -> SbpfJitContext {
    let stack_r10 = MM_STACK_START + cfg.stack_frame_size as u64;
    regs[10] = stack_r10;
    let mut ctx = SbpfJitContext::new_for_invoke(cu, 0, &regs);
    ctx.fixed_regions[2] = TlbEntry {
        vaddr: MM_STACK_START,
        read_len: stack.len() as u64,
        write_len: stack.len() as u64,
        host_ptr: stack.as_mut_ptr() as u64,
    };
    ctx.stack_bias = (stack.as_mut_ptr() as u64).wrapping_sub(MM_STACK_START);
    if !a1.is_empty() {
        ctx.tlb[tlb_bucket(A1)] = TlbEntry {
            vaddr: A1,
            read_len: a1.len() as u64,
            write_len: a1.len() as u64,
            host_ptr: a1.as_mut_ptr() as u64,
        };
    }
    if !a2.is_empty() {
        ctx.tlb[tlb_bucket(A2)] = TlbEntry {
            vaddr: A2,
            read_len: a2.len() as u64,
            write_len: a2.len() as u64,
            host_ptr: a2.as_mut_ptr() as u64,
        };
    }
    ctx
}

unsafe extern "C" fn fail_on_miss_trampoline(ctx_ptr: u64) -> u32 {
    let ctx = &mut *(ctx_ptr as *mut SbpfJitContext);
    if ctx.cb_kind == CB_KIND_RESOLVE_ADDR as u32 {
        ctx.exit_code = SbpfExitCode::ResolveMemFault as u32;
        return 1;
    }
    if ctx.cb_kind == CB_KIND_SLOW_MEM as u32 {
        ctx.exit_code = SbpfExitCode::AccessViolation as u32;
        return 1;
    }
    ctx.exit_code = SbpfExitCode::SyscallError as u32;
    1
}

struct SlowMemTable {
    regions: Vec<(u64, *mut u8, usize, bool)>,
}

unsafe extern "C" fn cow_slow_mem_trampoline(ctx_ptr: u64) -> u32 {
    let ctx = &mut *(ctx_ptr as *mut SbpfJitContext);
    if ctx.cb_kind == CB_KIND_RESOLVE_ADDR as u32 {
        ctx.exit_code = SbpfExitCode::ResolveMemFault as u32;
        return 1;
    }
    if ctx.cb_kind == CB_KIND_SLOW_MEM as u32 {
        let tbl = &*(ctx.user_data as *const SlowMemTable);
        let addr = ctx.slow_mem_addr;
        let is_store = ((ctx.syscall_or_op >> 8) & 1) != 0;
        let width = (ctx.syscall_or_op & 0xFF) as usize;
        for &(base, ptr, len, writable) in &tbl.regions {
            if addr >= base && addr.saturating_sub(base) + (width as u64) <= (len as u64) {
                if is_store && !writable {
                    ctx.exit_code = SbpfExitCode::AccessViolation as u32;
                    return 1;
                }
                let off = (addr - base) as usize;
                let p = ptr.add(off);
                if is_store {
                    let v = ctx.slow_mem_val.to_le_bytes();
                    std::ptr::copy_nonoverlapping(v.as_ptr(), p, width);
                } else {
                    let mut v = [0u8; 8];
                    std::ptr::copy_nonoverlapping(p, v.as_mut_ptr(), width);
                    ctx.slow_mem_val = u64::from_le_bytes(v);
                }
                return 0;
            }
        }
        ctx.exit_code = SbpfExitCode::AccessViolation as u32;
        return 1;
    }
    ctx.exit_code = SbpfExitCode::SyscallError as u32;
    1
}

// ============================================================================
// Minimal Exact sBPF V0 Reference Interpreter (matching Agave / SvmStepEquiv)
// ============================================================================

#[derive(Debug, Clone)]
struct InterpResult {
    exit_code: SbpfExitCode,
    regs: [u64; 11],
    cu_remaining: i64,
    next_pc: u64,
}

fn interp_run(
    cfg: SbpfCompileConfig,
    text: &[u8],
    start_pc: usize,
    cu_budget: i64,
    mut regs: [u64; 11],
    regions: &mut [(u64, Vec<u8>, bool)],
    lookup_internal: &dyn Fn(u32) -> Option<usize>,
) -> InterpResult {
    let num_slots = text.len() / 8;
    // Mark LDDW second slots (identical to LeanSvmJit/SvmStepEquiv prog.insns[pc] == None).
    let mut is_lddw_hi = vec![false; num_slots];
    {
        let mut p = 0;
        while p < num_slots {
            if text[p * 8] == 0x18 && p + 1 < num_slots {
                is_lddw_hi[p + 1] = true;
                p += 2;
            } else {
                p += 1;
            }
        }
    }

    let mut pc = start_pc;
    let mut cu = cu_budget;
    let mut frames: Vec<([u64; 5], usize)> = Vec::new();
    regs[10] = MM_STACK_START + cfg.stack_frame_size as u64;

    let read_mem = |regions: &[(u64, Vec<u8>, bool)], addr: u64, w: usize| -> Option<u64> {
        for (base, data, _) in regions {
            if addr >= *base && addr.saturating_sub(*base) + (w as u64) <= (data.len() as u64) {
                let off = (addr - *base) as usize;
                let mut buf = [0u8; 8];
                buf[..w].copy_from_slice(&data[off..off + w]);
                return Some(u64::from_le_bytes(buf));
            }
        }
        None
    };
    let write_mem = |regions: &mut [(u64, Vec<u8>, bool)], addr: u64, w: usize, val: u64| -> bool {
        for (base, data, writable) in regions {
            if addr >= *base && addr.saturating_sub(*base) + (w as u64) <= (data.len() as u64) {
                if !*writable {
                    return false;
                }
                let off = (addr - *base) as usize;
                let bytes = val.to_le_bytes();
                data[off..off + w].copy_from_slice(&bytes[..w]);
                return true;
            }
        }
        false
    };

    loop {
        if cu <= 0 {
            return InterpResult { exit_code: SbpfExitCode::OutOfCompute, regs, cu_remaining: cu, next_pc: pc as u64 };
        }
        if pc >= num_slots {
            cu -= 1;
            return InterpResult { exit_code: SbpfExitCode::ExecutionOverrun, regs, cu_remaining: cu, next_pc: pc as u64 };
        }
        cu -= 1;
        let off = pc * 8;
        let opc = text[off];
        let dst = (text[off + 1] & 0x0F) as usize;
        let src = (text[off + 1] >> 4) as usize;
        let o16 = i16::from_le_bytes([text[off + 2], text[off + 3]]);
        let imm_s = i32::from_le_bytes(text[off + 4..off + 8].try_into().unwrap());
        let imm_u = imm_s as u32;
        let imm64 = imm_s as i64 as u64;

        match opc {
            0x18 => {
                if pc + 1 >= num_slots {
                    return InterpResult { exit_code: SbpfExitCode::ExecutionOverrun, regs, cu_remaining: cu, next_pc: pc as u64 };
                }
                let hi = u32::from_le_bytes(text[(pc + 1) * 8 + 4..(pc + 1) * 8 + 8].try_into().unwrap());
                regs[dst] = (imm_u as u64) | ((hi as u64) << 32);
                pc += 2;
            }
            // ALU64
            0x07 => { regs[dst] = regs[dst].wrapping_add(imm64); pc += 1; }
            0x0f => { regs[dst] = regs[dst].wrapping_add(regs[src]); pc += 1; }
            0x17 => { regs[dst] = regs[dst].wrapping_sub(imm64); pc += 1; }
            0x1f => { regs[dst] = regs[dst].wrapping_sub(regs[src]); pc += 1; }
            0x57 => { regs[dst] &= imm64; pc += 1; }
            0x67 => { regs[dst] = regs[dst].wrapping_shl(imm_u & 63); pc += 1; }
            0x77 => { regs[dst] = regs[dst].wrapping_shr(imm_u & 63); pc += 1; }
            0xb7 => { regs[dst] = imm64; pc += 1; }
            0xbf => { regs[dst] = regs[src]; pc += 1; }
            // ALU32
            0x04 => { regs[dst] = (regs[dst] as u32).wrapping_add(imm_u) as i32 as i64 as u64; pc += 1; }
            0xb4 => { regs[dst] = imm_u as u64; pc += 1; }
            0x37 => {
                if imm64 == 0 {
                    return InterpResult { exit_code: SbpfExitCode::DivideByZero, regs, cu_remaining: cu, next_pc: pc as u64 };
                }
                regs[dst] /= imm64;
                pc += 1;
            }
            0x3f => {
                if regs[src] == 0 {
                    return InterpResult { exit_code: SbpfExitCode::DivideByZero, regs, cu_remaining: cu, next_pc: pc as u64 };
                }
                regs[dst] /= regs[src];
                pc += 1;
            }
            // LDX
            0x71 | 0x69 | 0x61 | 0x79 => {
                let w = match opc { 0x71 => 1, 0x69 => 2, 0x61 => 4, _ => 8 };
                let addr = regs[src].wrapping_add(o16 as i64 as u64);
                match read_mem(regions, addr, w) {
                    Some(v) => { regs[dst] = v; pc += 1; }
                    None => return InterpResult { exit_code: SbpfExitCode::AccessViolation, regs, cu_remaining: cu, next_pc: pc as u64 },
                }
            }
            // STX
            0x73 | 0x6b | 0x63 | 0x7b => {
                let w = match opc { 0x73 => 1, 0x6b => 2, 0x63 => 4, _ => 8 };
                let addr = regs[dst].wrapping_add(o16 as i64 as u64);
                if !write_mem(regions, addr, w, regs[src]) {
                    return InterpResult { exit_code: SbpfExitCode::AccessViolation, regs, cu_remaining: cu, next_pc: pc as u64 };
                }
                pc += 1;
            }
            // ST_IMM
            0x72 | 0x6a | 0x62 | 0x7a => {
                let w = match opc { 0x72 => 1, 0x6a => 2, 0x62 => 4, _ => 8 };
                let addr = regs[dst].wrapping_add(o16 as i64 as u64);
                if !write_mem(regions, addr, w, imm64) {
                    return InterpResult { exit_code: SbpfExitCode::AccessViolation, regs, cu_remaining: cu, next_pc: pc as u64 };
                }
                pc += 1;
            }
            // Jumps
            0x05 => { pc = ((pc as isize) + 1 + (o16 as isize)) as usize; }
            0x15 | 0x1d | 0x25 | 0x2d | 0x35 | 0x3d | 0x55 | 0x5d | 0xa5 | 0xad | 0xb5 | 0xbd => {
                let rhs = if (opc & 0x08) != 0 { regs[src] } else { imm64 };
                let lhs = regs[dst];
                let taken = match opc >> 4 {
                    0x1 => lhs == rhs,
                    0x2 => lhs > rhs,
                    0x3 => lhs >= rhs,
                    0x5 => lhs != rhs,
                    0xa => lhs < rhs,
                    0xb => lhs <= rhs,
                    _ => unreachable!(),
                };
                if taken {
                    pc = ((pc as isize) + 1 + (o16 as isize)) as usize;
                } else {
                    pc += 1;
                }
            }
            // CALL internal (relative when src==1 or via lookup_internal)
            0x85 => {
                let tgt = if src == 1 {
                    let t = (pc as isize) + 1 + (imm_s as isize);
                    if t >= 0 && (t as usize) < num_slots { Some(t as usize) } else { None }
                } else {
                    lookup_internal(imm_u)
                };
                let Some(t) = tgt else {
                    return InterpResult { exit_code: SbpfExitCode::CallOutsideTextSegment, regs, cu_remaining: cu, next_pc: pc as u64 };
                };
                if frames.len() + 1 >= cfg.max_call_depth {
                    return InterpResult { exit_code: SbpfExitCode::CallDepthExceeded, regs, cu_remaining: cu, next_pc: pc as u64 };
                }
                frames.push(([regs[6], regs[7], regs[8], regs[9], regs[10]], pc + 1));
                regs[10] = regs[10].wrapping_add(cfg.stack_frame_size as u64);
                pc = t;
            }
            // CALLX (exact SvmStepEquiv.lean:1142-1158 semantics!)
            0x8d => {
                let target_reg = (imm_u & 0x0F) as usize;
                let vaddr = regs[target_reg];
                if vaddr < cfg.text_vaddr {
                    return InterpResult { exit_code: SbpfExitCode::CallOutsideTextSegment, regs, cu_remaining: cu, next_pc: pc as u64 };
                }
                let diff = vaddr - cfg.text_vaddr;
                if (diff & 7) != 0 {
                    return InterpResult { exit_code: SbpfExitCode::CallOutsideTextSegment, regs, cu_remaining: cu, next_pc: pc as u64 };
                }
                let t = (diff >> 3) as usize;
                if t >= num_slots || is_lddw_hi[t] {
                    return InterpResult { exit_code: SbpfExitCode::CallOutsideTextSegment, regs, cu_remaining: cu, next_pc: pc as u64 };
                }
                if frames.len() + 1 >= cfg.max_call_depth {
                    return InterpResult { exit_code: SbpfExitCode::CallDepthExceeded, regs, cu_remaining: cu, next_pc: pc as u64 };
                }
                frames.push(([regs[6], regs[7], regs[8], regs[9], regs[10]], pc + 1));
                regs[10] = regs[10].wrapping_add(cfg.stack_frame_size as u64);
                pc = t;
            }
            // EXIT
            0x95 | 0x9d => {
                if let Some((saved, ret_pc)) = frames.pop() {
                    regs[6] = saved[0];
                    regs[7] = saved[1];
                    regs[8] = saved[2];
                    regs[9] = saved[3];
                    regs[10] = saved[4];
                    pc = ret_pc;
                } else {
                    return InterpResult { exit_code: SbpfExitCode::Ok, regs, cu_remaining: cu, next_pc: pc as u64 };
                }
            }
            other => panic!("interp_run: unsupported opcode 0x{other:02x} at pc={pc}"),
        }
    }
}


// ---------------------------------------------------------------------------------------- more cases
fn targets(i: u32) -> Option<usize> { if i < 100_000 { Some(i as usize) } else { None } }
const PAD: usize = 1 << 20;

#[derive(Debug, PartialEq)]
struct End { exit: SbpfExitCode, cu: i64, regs: Vec<u64>, a1: Vec<u8>, a2: Vec<u8>, stack: Vec<u8>, behind: usize }

fn jit(lazy: bool, text: &[u8], r3: u64, r4: u64, a: &[u8]) -> Result<End, String> {
    let cfg = default_cfg();
    let none = |_: u32| false;
    let p = SbpfCompiledProgram::compile_with_mode(cfg, text, 0, lazy, &none, &targets).map_err(|e| format!("{e:?}"))?;
    let mut buf = vec![0u8; stack_len(cfg) + PAD];
    buf[stack_len(cfg)..].fill(0xC7);
    let (mut m1, mut m2) = (a.to_vec(), a.to_vec());
    let table = SlowMemTable { regions: vec![(A1, m1.as_mut_ptr(), m1.len(), true), (A2, m2.as_mut_ptr(), m2.len(), true)] };
    let mut regs = [0u64; 11];
    (regs[1], regs[2], regs[3], regs[4]) = (A1, A2, r3, r4);
    let (stack, _) = buf.split_at_mut(stack_len(cfg));
    let mut ctx = make_ctx(cfg, 10_000, regs, stack, &mut m1, &mut m2);
    ctx.user_data = &table as *const SlowMemTable as *mut std::ffi::c_void;
    let exit = unsafe { p.run_with_text(&mut ctx, 0, text, &none, &targets, cow_slow_mem_trampoline).map_err(|e| format!("{e:?}"))? };
    let ok = exit == SbpfExitCode::Ok;
    Ok(End {
        exit, cu: ctx.cu_remaining,
        regs: if ok { ctx.regs[..10].to_vec() } else { vec![] },
        a1: if ok { m1.clone() } else { vec![] }, a2: if ok { m2.clone() } else { vec![] },
        stack: if ok { buf[..stack_len(cfg)].to_vec() } else { vec![] },
        behind: buf[stack_len(cfg)..].iter().filter(|&&b| b != 0xC7).count(),
    })
}
fn interp(text: &[u8], r3: u64, r4: u64, a: &[u8]) -> End {
    let cfg = default_cfg();
    let mut regs = [0u64; 11];
    (regs[1], regs[2], regs[3], regs[4]) = (A1, A2, r3, r4);
    let mut mem = vec![(MM_STACK_START, vec![0u8; stack_len(cfg)], true), (A1, a.to_vec(), true), (A2, a.to_vec(), true)];
    let r = interp_run(cfg, text, 0, 10_000, regs, &mut mem, &targets);
    let ok = r.exit_code == SbpfExitCode::Ok;
    End {
        exit: r.exit_code, cu: r.cu_remaining,
        regs: if ok { r.regs[..10].to_vec() } else { vec![] },
        a1: if ok { mem[1].1.clone() } else { vec![] }, a2: if ok { mem[2].1.clone() } else { vec![] },
        stack: if ok { mem[0].1.clone() } else { vec![] },
        behind: 0,
    }
}
fn short(e: &End) -> String {
    format!("{:?} cu {} regs {:x?} stack bytes set {} behind {}", e.exit, e.cu, e.regs, e.stack.iter().filter(|&&b| b != 0).count(), e.behind)
}

/// The report's other way out: a plain `ja` that leaves the window. Several bodies before it, in callees that save
/// nothing or only r6; every case prints whether each mode agrees with the interpreter.
#[test]
fn plain_ja_out_of_the_window() {
    let a = [1u8; 64];
    let bodies: [(&str, Vec<u64>); 6] = [
        ("ja alone", vec![]),
        ("add, then ja", vec![enc(0x07, 3, 0, 0, 1)]),
        ("branch over an exit", vec![enc(0x1d, 1, 1, 1, 0), enc(0x95, 0, 0, 0, 0)]),
        ("branch not taken", vec![enc(0x55, 1, 1, 1, 0)]),
        ("loop before it", vec![enc(0x07, 3, 0, 0, 1), enc(0xa5, 3, 0, -2, 15)]),
        ("stack write", vec![enc(0x7a, 10, 0, -8, 1)]),
    ];
    let (mut total, mut wrong) = (0, vec![]);
    for (name, prologue) in [("saves nothing", vec![]), ("saves r6", vec![enc(0xb7, 6, 0, 0, 5)])] {
        for (body, code) in &bodies {
            for distance in [10i16, 200, 255, 256, 260, 700, 5000] {
                for calls in [1, 100] {
                    let mut p = vec![
                        enc(0xb7, 8, 0, 0, calls),
                        enc(0x85, 0, 0, 0, 7), // 1: call 7
                        enc(0x7a, 10, 0, -8, 7),
                        enc(0x17, 8, 0, 0, 1),
                        enc(0x55, 8, 0, -4, 0),
                        enc(0x79, 0, 10, -8, 0),
                        enc(0x95, 0, 0, 0, 0),
                    ];
                    p.extend(prologue.clone());
                    p.extend(code.clone());
                    p.push(enc(0x05, 0, 0, distance, 0));
                    let len = p.len() + distance as usize + 1;
                    p.resize(len, enc(0x95, 0, 0, 0, 0));
                    let t = pack(&p);
                    let want = interp(&t, 0, 0, &a);
                    assert_eq!((want.exit, want.regs[0]), (SbpfExitCode::Ok, 7), "{name} {body} {distance} {calls}");
                    for lazy in [false, true] {
                        total += 1;
                        let got = jit(lazy, &t, 0, 0, &a).unwrap();
                        if got != want {
                            wrong.push(format!("{name}, {body}, ja +{distance}, {calls} calls, lazy={lazy}: {}", short(&got)));
                        }
                    }
                }
            }
        }
    }
    println!("plain ja: {total} runs, {} differ from the interpreter", wrong.len());
    for w in wrong.iter().take(8) { println!("DIFF {w}"); }
    assert!(wrong.is_empty());
}

struct Rng(u64);
impl Rng {
    fn n(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0.wrapping_mul(0x2545F4914F6CDD1D) >> 11
    }
    fn to(&mut self, k: usize) -> usize { (self.n() % k as u64) as usize }
    fn of<T: Copy>(&mut self, v: &[T]) -> T { v[self.to(v.len())] }
}

/// An instruction, and the label its offset goes to.
type Line = (u64, Option<usize>);

/// Something that does not jump: r0, r3, r4, r6..r9, the frame, the two accounts.
fn plain_op(r: &mut Rng, out: &mut Vec<Line>) {
    let d = r.of(&[0u8, 3, 4, 0, 3, 4, 6, 7, 8, 9]);
    let s = r.of(&[0u8, 3, 4, 6, 7, 8, 9]);
    let imm = r.of(&[0i32, 1, 2, 3, 7, -1, -4, 100, 0x7fff_ffff, i32::MIN]);
    let off = -8 * (1 + r.to(8) as i16);
    let w = r.to(4);
    match r.to(12) {
        0 => out.push((enc(r.of(&[0x07, 0x17, 0x57, 0xb7, 0x04, 0xb4]), d, 0, 0, imm), None)),
        1 => out.push((enc(r.of(&[0x0f, 0x1f, 0xbf]), d, s, 0, 0), None)),
        2 => out.push((enc(r.of(&[0x67, 0x77]), d, 0, 0, r.to(40) as i32), None)),
        3 => out.push((enc(r.of(&[0x73, 0x6b, 0x63, 0x7b]), 10, s, off, 0), None)),
        4 => out.push((enc(r.of(&[0x71, 0x69, 0x61, 0x79]), d, 10, off, 0), None)),
        5 => out.push((enc(r.of(&[0x72, 0x6a, 0x62, 0x7a]), 10, 0, off, imm), None)),
        6 => out.push((enc([0x71, 0x69, 0x61, 0x79][w], d, 1 + r.to(2) as u8, r.to(56) as i16, 0), None)),
        7 => out.push((enc([0x73, 0x6b, 0x63, 0x7b][w], 1 + r.to(2) as u8, s, r.to(56) as i16, 0), None)),
        8 => out.push((enc(0x37, d, 0, 0, 1 + r.to(9) as i32), None)),
        _ => out.push((enc(r.of(&[0x07, 0x0f]), d, s, 0, if r.to(2) == 0 { imm } else { 1 }), None)),
    }
    // `add` with a register takes no immediate.
    let last = out.last_mut().unwrap();
    if last.0 & 0xff == 0x0f { last.0 &= 0x0000_0000_ffff_ffff; }
}
fn jcc(r: &mut Rng, label: usize, out: &mut Vec<Line>) {
    let opc = r.of(&[0x15u8, 0x1d, 0x25, 0x2d, 0x35, 0x3d, 0x55, 0x5d, 0xa5, 0xad, 0xb5, 0xbd]);
    let d = r.of(&[0u8, 3, 4, 5]);
    let (s, imm) = if opc & 8 != 0 { (r.of(&[0u8, 3, 4]), 0) } else { (0, r.of(&[0i32, 1, 3, 4, 9, -1])) };
    out.push((enc(opc, d, s, 0, imm), Some(label)));
}

/// A program: main keeps values in r6..r9 and its frame around three calls; one to three callees, each with code
/// near it and code far behind it. Jumps go forward, apart from bounded loops on r5.
fn generate(r: &mut Rng) -> Vec<u8> {
    let callees = 1 + r.to(3);
    let mut text: Vec<u64> = vec![enc(0xb7, 6, 0, 0, 1006), enc(0xb7, 7, 0, 0, 1007), enc(0xb7, 8, 0, 0, 1008), enc(0xb7, 9, 0, 0, 1009), enc(0x7a, 10, 0, -8, 7)];
    let mut calls = vec![];
    for round in 0..3i16 {
        text.push(enc(0xb7, 5, 0, 0, 0));
        calls.push((text.len(), r.to(callees)));
        text.push(enc(0x85, 0, 0, 0, 0));
        text.push(enc(0x7b, 10, 0, -24 - 8 * round, 0));
    }
    text.extend([enc(0x79, 5, 10, -8, 0), enc(0x95, 0, 0, 0, 0)]);
    let mut starts = vec![];
    let mut inner_calls = vec![];
    for c in 0..callees {
        starts.push(text.len());
        let blocks = 2 + r.to(6);
        // Labels 0..blocks are the blocks; the far ones start at `far`.
        let far = 1 + r.to(blocks - 1);
        let mut code: Vec<Vec<Line>> = vec![];
        for b in 0..blocks {
            let mut out = vec![];
            if b == 0 {
                let used: &[u64] = match r.to(7) {
                    0 | 1 => &[],
                    2 => &[enc(0xb7, 6, 0, 0, 61)],
                    3 => &[enc(0x7b, 10, 3, -16, 0)],
                    4 => &[enc(0xb7, 6, 0, 0, 61), enc(0x7b, 10, 3, -16, 0)],
                    5 => &[enc(0xb7, 6, 0, 0, 61), enc(0xb7, 7, 0, 0, 71)],
                    _ => &[enc(0xb7, 6, 0, 0, 61), enc(0xb7, 7, 0, 0, 71), enc(0xb7, 8, 0, 0, 81)],
                };
                out.extend(used.iter().map(|&i| (i, None)));
            }
            // Mostly the callee keeps to what its first block saves, so that it stays one of the small kinds.
            let rich = r.to(3) == 0;
            for _ in 0..r.to(4) {
                let mut op = vec![];
                plain_op(r, &mut op);
                let dst = (op[0].0 >> 8) & 0xf;
                let src = (op[0].0 >> 12) & 0xf;
                if rich || (dst < 6 || dst == 10) && src < 6 || src == 10 { out.extend(op); }
            }
            let later = |r: &mut Rng| b + 1 + r.to(blocks - b - 1);
            if b + 1 < blocks {
                match r.to(8) {
                    0 | 1 => { let t = later(r); jcc(r, t, &mut out) }
                    2 => { let t = later(r); out.push((enc(0x05, 0, 0, 0, 0), Some(t))) }
                    3 | 4 => {
                        // A bounded loop with a way out to a later block.
                        let t = later(r);
                        let head = out.len();
                        let shape = r.to(4);
                        if shape == 0 { jcc(r, t, &mut out); }
                        out.push((enc(0x07, 5, 0, 0, 1), None));
                        if shape == 1 { jcc(r, t, &mut out); }
                        if shape == 2 {
                            out.extend([(enc(0xbf, 0, 1, 0, 0), None), (enc(0x0f, 0, 5, 0, 0), None), (enc(0x71, 0, 0, 0, 0), None)]);
                            out.push((enc(0x1d, 0, 3, 0, 0), Some(t)));
                        }
                        if r.to(2) == 0 { out.push((enc(0x07, 0, 0, 0, 3), None)); }
                        let back = head as i16 - out.len() as i16 - 1;
                        out.push((enc(0xa5, 5, 0, back, 3 + r.to(14) as i32), None));
                        if r.to(2) == 0 { out.push((enc(0x05, 0, 0, 0, 0), Some(t))); }
                    }
                    5 if c + 1 < callees => { inner_calls.push((c, b, out.len(), c + 1 + r.to(callees - c - 1))); out.push((enc(0x85, 0, 0, 0, 0), None)); }
                    6 => out.push((enc(0x95, 0, 0, 0, 0), None)),
                    _ => {}
                }
            }
            if b + 1 == far || b + 1 == blocks { out.push((enc(0x95, 0, 0, 0, 0), None)); }
            code.push(out);
        }
        // Place the blocks: the near ones, exits up to the distance, the far ones.
        let gap = r.of(&[0usize, 8, 200, 250, 256, 257, 300, 700]);
        let base = text.len();
        let mut at = vec![0usize; blocks];
        let mut pos = base;
        for b in 0..blocks {
            if b == far { pos += gap; }
            at[b] = pos;
            pos += code[b].len();
        }
        for (b, out) in code.iter().enumerate() {
            text.resize(at[b], enc(0x95, 0, 0, 0, 0));
            for (k, &(insn, label)) in out.iter().enumerate() {
                let here = at[b] + k;
                text.push(match label {
                    Some(l) => (insn & !0xffff_0000) | (((at[l] as i64 - here as i64 - 1) as u16 as u64) << 16),
                    None => insn,
                });
            }
        }
        for ic in inner_calls.iter_mut().filter(|ic: &&mut (usize, usize, usize, usize)| ic.0 == c) {
            ic.2 += at[ic.1];
        }
    }
    let call = |to: usize| enc(0x85, 0, 0, 0, to as i32);
    for (at, c) in calls { text[at] = call(starts[c]); }
    for (_, _, at, to) in inner_calls { text[at] = call(starts[to]); }
    pack(&text)
}

#[test]
fn random_callers_and_callees() {
    let secs: u64 = std::env::var("SECONDS_LAZY").ok().and_then(|s| s.parse().ok()).unwrap_or(40);
    let seed0: u64 = std::env::var("SEED").ok().and_then(|s| s.parse().ok()).unwrap_or(1);
    let end = std::time::Instant::now() + std::time::Duration::from_secs(secs);
    let mut exits = std::collections::BTreeMap::<String, u64>::new();
    let (mut n, mut wrong) = (0u64, [0u64; 2]);
    let mut first = vec![];
    let mut a = [0u8; 64];
    a.iter_mut().enumerate().for_each(|(i, b)| *b = (i % 7) as u8);
    let mut seed = seed0;
    while std::time::Instant::now() < end {
        let mut r = Rng(seed.wrapping_mul(0x9E3779B97F4A7C15) | 1);
        let t = generate(&mut r);
        let (r3, r4) = r.of(&[(0u64, 0u64), (9, 9), (9, 4), (3, 8), (u64::MAX, 2), (12, u64::MAX)]);
        let want = interp(&t, r3, r4, &a);
        *exits.entry(format!("{:?}", want.exit)).or_default() += 1;
        for lazy in [false, true] {
            let got = std::panic::catch_unwind(|| jit(lazy, &t, r3, r4, &a));
            let bad = match &got {
                Ok(Ok(e)) => (e != &want).then(|| short(e)),
                Ok(Err(e)) => Some(format!("error {e}")),
                Err(_) => Some("panic".into()),
            };
            if let Some(b) = bad {
                wrong[lazy as usize] += 1;
                if first.len() < 6 {
                    first.push(format!("seed {seed} lazy={lazy} r3={r3} r4={r4} ({} slots): want {} | got {b}", t.len() / 8, short(&want)));
                }
            }
        }
        n += 1;
        seed += 1;
    }
    println!("random: {n} programs from seed {seed0}; interpreter ends {exits:?}; differing: eager {}, lazy {}", wrong[0], wrong[1]);
    for f in &first { println!("DIFF {f}"); }
    assert_eq!(wrong, [0, 0]);
}
