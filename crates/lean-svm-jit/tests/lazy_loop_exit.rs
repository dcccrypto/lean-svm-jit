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


// ---------------------------------------------------------------------------------------- my tests
/// `call` takes the slot, as in the helpers above.
fn targets(i: u32) -> Option<usize> { if i < 100_000 { Some(i as usize) } else { None } }
const PAD: usize = 1 << 20;

/// (exit code, r0, words changed behind the stack buffer)
fn jit(lazy: bool, text: &[u8], r2: u64) -> (SbpfExitCode, u64, usize) {
    let cfg = default_cfg();
    let none = |_: u32| false;
    let p = SbpfCompiledProgram::compile_with_mode(cfg, text, 0, lazy, &none, &targets).unwrap();
    let mut buf = vec![0u8; stack_len(cfg) + PAD];
    buf[stack_len(cfg)..].fill(0xC7);
    let mut regs = [0u64; 11];
    regs[2] = r2;
    let (stack, _) = buf.split_at_mut(stack_len(cfg));
    let mut ctx = make_ctx(cfg, 1_000_000, regs, stack, &mut [], &mut []);
    let rc = unsafe { p.run_with_text(&mut ctx, 0, text, &none, &targets, fail_on_miss_trampoline).unwrap() };
    let r0 = ctx.regs[0];
    (rc, r0, buf[stack_len(cfg)..].chunks(8).filter(|c| c.iter().any(|&b| b != 0xC7)).count())
}
fn interp(text: &[u8], r2: u64) -> (SbpfExitCode, u64) {
    let cfg = default_cfg();
    let mut regs = [0u64; 11];
    regs[2] = r2;
    let mut mem = vec![(MM_STACK_START, vec![0u8; stack_len(cfg)], true)];
    let r = interp_run(cfg, text, 0, 1_000_000, regs, &mut mem, &targets);
    (r.exit_code, r.regs[0])
}

/// The caller keeps 7 in its frame, calls a search loop, reads the 7 back. The loop is left at once if r1 = r2.
fn program(exit: i16) -> Vec<u8> {
    let mut p = vec![
        enc(0x7a, 10, 0, -8, 7), // stdw [r10-8], 7
        enc(0x85, 0, 0, 0, 4),   // call 4
        enc(0x79, 0, 10, -8, 0), // ldxdw r0, [r10-8]
        enc(0x95, 0, 0, 0, 0),
        enc(0x1d, 1, 2, exit, 0), // 4: jeq r1, r2, +exit
        enc(0x07, 3, 0, 0, 1),
        enc(0xa5, 3, 0, -3, 15), // jlt r3, 15, -3
        enc(0x95, 0, 0, 0, 0),
    ];
    while p.len() < 6 + exit as usize { p.push(enc(0x95, 0, 0, 0, 0)); }
    pack(&p)
}

#[test]
fn caller_keeps_its_frame() {
    for (exit, r2) in [(200, 0), (260, 9), (260, 0)] {
        let t = program(exit);
        let want = interp(&t, r2);
        assert_eq!(want.1, 7);
        let (e, l) = (jit(false, &t, r2), jit(true, &t, r2));
        assert_eq!((e.0, e.1), want, "eager, exit +{exit}, r2 = {r2}");
        assert_eq!((l.0, l.1), want, "lazy, exit +{exit}, r2 = {r2}");
    }
}

/// 100 calls, each followed by a write to the caller's frame: the write must stay in the stack.
#[test]
fn writes_stay_in_the_stack() {
    let mut p = vec![
        enc(0xb7, 8, 0, 0, 100),
        enc(0x85, 0, 0, 0, 6),   // 1: call 6
        enc(0x7a, 10, 0, -8, 7), // stdw [r10-8], 7
        enc(0x17, 8, 0, 0, 1),
        enc(0x55, 8, 0, -4, 0), // jne r8, 0, -4
        enc(0x95, 0, 0, 0, 0),
        enc(0x1d, 1, 2, 260, 0), // 6: the same callee
        enc(0x07, 3, 0, 0, 1),
        enc(0xa5, 3, 0, -3, 15),
        enc(0x95, 0, 0, 0, 0),
    ];
    while p.len() < 268 { p.push(enc(0x95, 0, 0, 0, 0)); }
    let t = pack(&p);
    assert_eq!(jit(false, &t, 0).2, 0, "eager");
    assert_eq!(jit(true, &t, 0).2, 0, "lazy: words written behind the stack buffer");
}
