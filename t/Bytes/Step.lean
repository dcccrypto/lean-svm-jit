
import LeanSvmJit.SbpfSem
open LeanSvmJit.Sbpf

namespace Bytes

@[reducible] def mkSt (r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 : UInt64) (pc : Nat) (cu : Int64)
    (fr : Array CallFrame) (mem : GuestMem) : VmState :=
  { regs := #[r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10], pc := pc, cu := cu, frames := fr, mem := mem }

@[reducible] def rd (w : MemWidth) (b : ByteArray) (off : Nat) : UInt64 :=
  match w with
  | .b1 => (b.get! off).toUInt64
  | .b2 => (readU16LE b off).toUInt64
  | .b4 => (readU32LE b off).toUInt64
  | .b8 => readU64LE b off

@[reducible] def withIn (m : GuestMem) (d : ByteArray) : GuestMem :=
  { m with input := { m.input with data := d } }

structure Layout (m : GuestMem) (inp : ByteArray) : Prop where
  stackV : m.stack.vaddr = 0x200000000
  stackSz : m.stack.data.size ≤ 0x100000000
  inV : m.input.vaddr = 0x400000000
  inD : m.input.data = inp
  inW : m.input.writable = true

theorem Layout.withIn {m : GuestMem} {inp : ByteArray} (L : Layout m inp) (d : ByteArray) :
    Layout (withIn m d) d :=
  ⟨L.stackV, L.stackSz, L.inV, rfl, L.inW⟩

theorem bytes_le (w : MemWidth) : w.bytes.toNat ≤ 8 := by cases w <;> decide

theorem load_input {m : GuestMem} {inp : ByteArray} (L : Layout m inp) (w : MemWidth) (a : UInt64) (off : Nat)
    (ha : a.toNat = 0x400000000 + off) (hb : off + w.bytes.toNat ≤ inp.size) :
    m.load w a = some (rd w inp off) := by
  have hw := bytes_le w
  have hlt : a.toNat < 2 ^ 64 := a.toNat_lt
  have hstack : m.stack.offsetOf a w.bytes = none := by
    unfold MemRegion.offsetOf
    rw [L.stackV]
    have h1 : a ≥ (0x200000000 : UInt64) := by
      rw [ge_iff_le, UInt64.le_iff_toNat_le]; simp only [UInt64.reduceToNat]; omega
    have h2 : (a - 0x200000000).toNat = a.toNat - 0x200000000 := by
      rw [UInt64.toNat_sub_of_le _ _ h1]; rfl
    have hs := L.stackSz
    simp only [h1, ite_true, h2]
    have : ¬ (a.toNat - 0x200000000 + w.bytes.toNat ≤ m.stack.data.size) := by omega
    simp [this]
  have hin : m.input.offsetOf a w.bytes = some off := by
    unfold MemRegion.offsetOf
    rw [L.inV, L.inD]
    have h1 : a ≥ (0x400000000 : UInt64) := by
      rw [ge_iff_le, UInt64.le_iff_toNat_le]; simp only [UInt64.reduceToNat]; omega
    have h2 : (a - 0x400000000).toNat = off := by
      rw [UInt64.toNat_sub_of_le _ _ h1]; simp only [UInt64.reduceToNat]; omega
    simp only [h1, ite_true, h2]
    simp [hb]
  unfold GuestMem.load
  simp only [hstack, hin, L.inD]
  cases w <;> rfl

theorem store_input {m : GuestMem} {inp : ByteArray} (L : Layout m inp) (w : MemWidth) (a v : UInt64) (off : Nat)
    (ha : a.toNat = 0x400000000 + off) (hb : off + w.bytes.toNat ≤ inp.size) :
    m.store w a v = some (withIn m (writeBytesLE inp off w v)) := by
  have hw := bytes_le w
  have hstack : m.stack.offsetOf a w.bytes = none := by
    unfold MemRegion.offsetOf
    rw [L.stackV]
    have h1 : a ≥ (0x200000000 : UInt64) := by
      rw [ge_iff_le, UInt64.le_iff_toNat_le]; simp only [UInt64.reduceToNat]; omega
    have h2 : (a - 0x200000000).toNat = a.toNat - 0x200000000 := by
      rw [UInt64.toNat_sub_of_le _ _ h1]; rfl
    have hs := L.stackSz
    simp only [h1, ite_true, h2]
    have : ¬ (a.toNat - 0x200000000 + w.bytes.toNat ≤ m.stack.data.size) := by omega
    simp [this]
  have hin : m.input.offsetOf a w.bytes = some off := by
    unfold MemRegion.offsetOf
    rw [L.inV, L.inD]
    have h1 : a ≥ (0x400000000 : UInt64) := by
      rw [ge_iff_le, UInt64.le_iff_toNat_le]; simp only [UInt64.reduceToNat]; omega
    have h2 : (a - 0x400000000).toNat = off := by
      rw [UInt64.toNat_sub_of_le _ _ h1]; simp only [UInt64.reduceToNat]; omega
    simp only [h1, ite_true, h2]
    simp [hb]
  unfold GuestMem.store
  simp only [hstack, hin]
  rw [ite_cond_eq_true _ _ (eq_true L.inW), L.inD]

variable {prog : VerifiedProgram} {sys : SyscallHandler} {st st' : VmState} {cu' : Int64}

theorem load_input_w {m : GuestMem} {inp : ByteArray} (L : Layout m inp) (d : ByteArray) (w : MemWidth) (a : UInt64)
    (off : Nat) (ha : a.toNat = 0x400000000 + off) (hb : off + w.bytes.toNat ≤ d.size) :
    (withIn m d).load w a = some (rd w d off) := load_input (L.withIn d) w a off ha hb

theorem store_input_w {m : GuestMem} {inp : ByteArray} (L : Layout m inp) (d : ByteArray) (w : MemWidth)
    (a v : UInt64) (off : Nat) (ha : a.toNat = 0x400000000 + off) (hb : off + w.bytes.toNat ≤ d.size) :
    (withIn m d).store w a v = some (withIn m (writeBytesLE d off w v)) := store_input (L.withIn d) w a v off ha hb

theorem step_ldx {w : MemWidth} {dst src : Reg} {off : Int16} {v : UInt64}
    (hcu : ¬ st.cu ≤ 0) (hpc : ¬ st.pc ≥ prog.numSlots)
    (hi : prog.insns[st.pc]! = some (.ldx w dst src off))
    {a : UInt64} (ha : st.getReg src + Int64.toUInt64 (Int64.ofInt off.toInt) = a)
    (hl : st.mem.load w a = some v)
    (hc : st.cu - 1 = cu')
    (hS : { ({ st with cu := cu' } : VmState).setReg dst v with pc := st.pc + 1 } = st') :
    stepInsn prog sys st = .cont st' := by
  subst hS; subst hc; subst ha
  unfold stepInsn
  rw [if_neg hcu, if_neg hpc]
  simp_all [Insn.slots, VmState.getReg, VmState.setReg]

theorem step_stx {w : MemWidth} {dst src : Reg} {off : Int16} {mem' : GuestMem}
    (hcu : ¬ st.cu ≤ 0) (hpc : ¬ st.pc ≥ prog.numSlots)
    (hi : prog.insns[st.pc]! = some (.stx w dst src off))
    {a x : UInt64} (ha : st.getReg dst + Int64.toUInt64 (Int64.ofInt off.toInt) = a) (hx : st.getReg src = x)
    (hl : st.mem.store w a x = some mem')
    (hc : st.cu - 1 = cu')
    (hS : { st with cu := cu', mem := mem', pc := st.pc + 1 } = st') :
    stepInsn prog sys st = .cont st' := by
  subst hS; subst hc; subst ha; subst hx
  unfold stepInsn
  rw [if_neg hcu, if_neg hpc]
  simp_all [Insn.slots, VmState.getReg]

theorem step_stImm {w : MemWidth} {dst : Reg} {off : Int16} {imm : Int32} {mem' : GuestMem}
    (hcu : ¬ st.cu ≤ 0) (hpc : ¬ st.pc ≥ prog.numSlots)
    (hi : prog.insns[st.pc]! = some (.stImm w dst off imm))
    {a x : UInt64} (ha : st.getReg dst + Int64.toUInt64 (Int64.ofInt off.toInt) = a) (hx : sext32To64 imm = x)
    (hl : st.mem.store w a x = some mem')
    (hc : st.cu - 1 = cu')
    (hS : { st with cu := cu', mem := mem', pc := st.pc + 1 } = st') :
    stepInsn prog sys st = .cont st' := by
  subst hS; subst hc; subst ha; subst hx
  unfold stepInsn
  rw [if_neg hcu, if_neg hpc]
  simp_all [Insn.slots, VmState.getReg]

theorem step_alu64Imm {op : AluOp} {dst : Reg} {imm : Int32} {v : UInt64}
    (hcu : ¬ st.cu ≤ 0) (hpc : ¬ st.pc ≥ prog.numSlots)
    (hi : prog.insns[st.pc]! = some (.alu64Imm op dst imm))
    (he : evalAlu64 prog.version op true (st.getReg dst) (sext32To64 imm) = some v)
    (hc : st.cu - 1 = cu')
    (hS : { ({ st with cu := cu' } : VmState).setReg dst v with pc := st.pc + 1 } = st') :
    stepInsn prog sys st = .cont st' := by
  subst hS; subst hc
  unfold stepInsn
  rw [if_neg hcu, if_neg hpc]
  simp_all [Insn.slots, VmState.getReg, VmState.setReg]

theorem step_alu64Reg {op : AluOp} {dst src : Reg} {v : UInt64}
    (hcu : ¬ st.cu ≤ 0) (hpc : ¬ st.pc ≥ prog.numSlots)
    (hi : prog.insns[st.pc]! = some (.alu64Reg op dst src))
    (he : evalAlu64 prog.version op false (st.getReg dst) (st.getReg src) = some v)
    (hc : st.cu - 1 = cu')
    (hS : { ({ st with cu := cu' } : VmState).setReg dst v with pc := st.pc + 1 } = st') :
    stepInsn prog sys st = .cont st' := by
  subst hS; subst hc
  unfold stepInsn
  rw [if_neg hcu, if_neg hpc]
  simp_all [Insn.slots, VmState.getReg, VmState.setReg]

theorem step_alu32Imm {op : AluOp} {dst : Reg} {imm : Int32} {v : UInt64}
    (hcu : ¬ st.cu ≤ 0) (hpc : ¬ st.pc ≥ prog.numSlots)
    (hi : prog.insns[st.pc]! = some (.alu32Imm op dst imm))
    (he : evalAlu32 prog.version op true (st.getReg dst) (sext32To64 imm) = some v)
    (hc : st.cu - 1 = cu')
    (hS : { ({ st with cu := cu' } : VmState).setReg dst v with pc := st.pc + 1 } = st') :
    stepInsn prog sys st = .cont st' := by
  subst hS; subst hc
  unfold stepInsn
  rw [if_neg hcu, if_neg hpc]
  simp_all [Insn.slots, VmState.getReg, VmState.setReg]

theorem step_alu32Reg {op : AluOp} {dst src : Reg} {v : UInt64}
    (hcu : ¬ st.cu ≤ 0) (hpc : ¬ st.pc ≥ prog.numSlots)
    (hi : prog.insns[st.pc]! = some (.alu32Reg op dst src))
    (he : evalAlu32 prog.version op false (st.getReg dst) (st.getReg src) = some v)
    (hc : st.cu - 1 = cu')
    (hS : { ({ st with cu := cu' } : VmState).setReg dst v with pc := st.pc + 1 } = st') :
    stepInsn prog sys st = .cont st' := by
  subst hS; subst hc
  unfold stepInsn
  rw [if_neg hcu, if_neg hpc]
  simp_all [Insn.slots, VmState.getReg, VmState.setReg]

theorem step_lddw {dst : Reg} {imm : UInt64}
    (hcu : ¬ st.cu ≤ 0) (hpc : ¬ st.pc ≥ prog.numSlots)
    (hi : prog.insns[st.pc]! = some (.lddw dst imm))
    (hc : st.cu - 1 = cu')
    (hS : { ({ st with cu := cu' } : VmState).setReg dst imm with pc := st.pc + 2 } = st') :
    stepInsn prog sys st = .cont st' := by
  subst hS; subst hc
  unfold stepInsn
  rw [if_neg hcu, if_neg hpc]
  simp_all [Insn.slots, VmState.getReg, VmState.setReg]

theorem step_ja {off : Int16}
    (hcu : ¬ st.cu ≤ 0) (hpc : ¬ st.pc ≥ prog.numSlots)
    (hi : prog.insns[st.pc]! = some (.ja off))
    (hc : st.cu - 1 = cu')
    (hS : { st with cu := cu', pc := jumpTargetPc st.pc off } = st') :
    stepInsn prog sys st = .cont st' := by
  subst hS; subst hc
  unfold stepInsn
  rw [if_neg hcu, if_neg hpc]
  simp_all [Insn.slots]

theorem step_jcc64Imm {cond : JmpCond} {dst : Reg} {off : Int16} {imm : Int32} {t : Bool}
    (hcu : ¬ st.cu ≤ 0) (hpc : ¬ st.pc ≥ prog.numSlots)
    (hi : prog.insns[st.pc]! = some (.jcc64Imm cond dst off imm))
    (ht : evalJcc64 cond (st.getReg dst) (sext32To64 imm) = t)
    (hc : st.cu - 1 = cu')
    (hS : { st with cu := cu', pc := if t then jumpTargetPc st.pc off else st.pc + 1 } = st') :
    stepInsn prog sys st = .cont st' := by
  subst hS; subst hc
  unfold stepInsn
  rw [if_neg hcu, if_neg hpc]
  simp_all [Insn.slots, VmState.getReg]

theorem step_jcc64Reg {cond : JmpCond} {dst src : Reg} {off : Int16} {t : Bool}
    (hcu : ¬ st.cu ≤ 0) (hpc : ¬ st.pc ≥ prog.numSlots)
    (hi : prog.insns[st.pc]! = some (.jcc64Reg cond dst src off))
    (ht : evalJcc64 cond (st.getReg dst) (st.getReg src) = t)
    (hc : st.cu - 1 = cu')
    (hS : { st with cu := cu', pc := if t then jumpTargetPc st.pc off else st.pc + 1 } = st') :
    stepInsn prog sys st = .cont st' := by
  subst hS; subst hc
  unfold stepInsn
  rw [if_neg hcu, if_neg hpc]
  simp_all [Insn.slots, VmState.getReg]

theorem step_exit_top
    (hcu : ¬ st.cu ≤ 0) (hpc : ¬ st.pc ≥ prog.numSlots)
    (hi : prog.insns[st.pc]! = some .exit)
    (hf : st.frames.size = 0)
    (hc : st.cu - 1 = cu')
    (hS : { st with cu := cu' } = st') :
    stepInsn prog sys st = .halt .ok st' := by
  subst hS; subst hc
  unfold stepInsn
  rw [if_neg hcu, if_neg hpc]
  simp_all

theorem run_cont {n : Nat} {st st' : VmState} {r : StepOutcome}
    (h : stepInsn prog sys st = .cont st') (hr : runFuel prog sys n st' = r) :
    runFuel prog sys (n + 1) st = r := by
  simp only [runFuel, h, hr]

theorem run_halt {n : Nat} {st st' : VmState} {c : ExitCode}
    (h : stepInsn prog sys st = .halt c st') :
    runFuel prog sys (n + 1) st = .halt c st' := by
  simp only [runFuel, h]

theorem cu_pos (c : Int64) (k n : Nat) (hn : (n : Int) ≤ c.toInt) (hk : k < n) (hk2 : k < 2 ^ 32) :
    ¬ (c - Int64.ofNat k ≤ 0) := by
  intro h
  rw [Int64.le_iff_toInt_le, Int64.toInt_sub, Int64.toInt_ofNat_of_lt (by omega)] at h
  have hc := Int64.toInt_lt c
  have h0 : (0 : Int64).toInt = 0 := rfl
  rw [h0] at h
  simp only [Int.bmod] at h
  omega

theorem cu_next (c : Int64) (k : Nat) : c - Int64.ofNat k - 1 = c - Int64.ofNat (k + 1) := by
  rw [Int64.sub_sub]
  congr 1
  rw [Int64.ofNat_add]
  rfl

theorem pc_lt {n pc : Nat} (hN : prog.numSlots = n) (h : pc < n) : ¬ pc ≥ prog.numSlots := by
  rw [hN]; omega

theorem addr_rel (A : UInt64) (k : Nat) (h : A.toNat + k < 2 ^ 32) :
    (0x400000000 + A + UInt64.ofNat k).toNat = 0x400000000 + (A.toNat + k) := by
  have hk : (UInt64.ofNat k).toNat = k := by
    rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  rw [UInt64.toNat_add, UInt64.toNat_add, hk]
  simp only [UInt64.reduceToNat]
  omega

theorem addr_rel2 (A : UInt64) (k1 k2 : Nat) (h : A.toNat + k1 + k2 < 2 ^ 32) :
    (0x400000000 + A + UInt64.ofNat k1 + UInt64.ofNat k2).toNat = 0x400000000 + (A.toNat + (k1 + k2)) := by
  have hk1 : (UInt64.ofNat k1).toNat = k1 := by
    rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  have hk2 : (UInt64.ofNat k2).toNat = k2 := by
    rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_add, hk1, hk2]
  simp only [UInt64.reduceToNat]
  omega

theorem addr_rel0 (A : UInt64) (h : A.toNat < 2 ^ 32) :
    (0x400000000 + A).toNat = 0x400000000 + A.toNat := by
  rw [UInt64.toNat_add]
  simp only [UInt64.reduceToNat]
  omega

theorem size_set! (b : ByteArray) (i : Nat) (v : UInt8) : (b.set! i v).size = b.size := by
  cases b with
  | mk d => show (d.set! i v).size = d.size; exact Array.size_setIfInBounds ..

theorem get!_set!_ne (b : ByteArray) (i j : Nat) (v : UInt8) (h : i ≠ j) : (b.set! i v).get! j = b.get! j := by
  cases b with
  | mk d =>
    show (d.set! i v)[j]! = d[j]!
    simp only [Array.set!_eq_setIfInBounds, getElem!_def, Array.getElem?_setIfInBounds_ne h]

theorem size_writeBytesLE (b : ByteArray) (off : Nat) (w : MemWidth) (v : UInt64) :
    (writeBytesLE b off w v).size = b.size := by
  cases w <;> simp only [writeBytesLE, size_set!]

theorem get!_writeBytesLE_out (b : ByteArray) (off : Nat) (w : MemWidth) (v : UInt64) (j : Nat)
    (h : j < off ∨ off + w.bytes.toNat ≤ j) : (writeBytesLE b off w v).get! j = b.get! j := by
  cases w <;> simp only [MemWidth.bytes, UInt64.reduceToNat] at h <;> simp only [writeBytesLE] <;>
    repeat (rw [get!_set!_ne _ _ _ _ (by omega)])

theorem get!_set!_eq (b : ByteArray) (i : Nat) (v : UInt8) (h : i < b.size) : (b.set! i v).get! i = v := by
  cases b with
  | mk d =>
    show (d.set! i v)[i]! = v
    have h' : i < d.size := h
    simp [Array.set!_eq_setIfInBounds, h']

theorem or_shl (x b k : Nat) (h : x < 2 ^ k) : x ||| (b <<< k) = x + b * 2 ^ k := by
  rw [Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt h, Nat.shiftLeft_eq]
  omega

theorem byteN (v s : UInt64) (k : Nat) (hs : s.toNat = k) (hk : k < 64) :
    (((v >>> s) &&& 0xFF).toUInt8).toNat = v.toNat / 2 ^ k % 256 := by
  simp only [UInt64.toNat_toUInt8, UInt64.toNat_and, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow, hs,
    Nat.mod_eq_of_lt hk]
  have : (0xFF : UInt64).toNat = 2 ^ 8 - 1 := rfl
  rw [this, Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem byte0 (v : UInt64) : ((v &&& 0xFF).toUInt8).toNat = v.toNat % 256 := by
  simp only [UInt64.toNat_toUInt8, UInt64.toNat_and]
  have : (0xFF : UInt64).toNat = 2 ^ 8 - 1 := rfl
  rw [this, Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem word4 (a b c d : UInt8) :
    (a.toUInt32 ||| (b.toUInt32 <<< 8) ||| (c.toUInt32 <<< 16) ||| (d.toUInt32 <<< 24)).toNat
      = a.toNat + b.toNat * 2 ^ 8 + c.toNat * 2 ^ 16 + d.toNat * 2 ^ 24 := by
  have ha := a.toNat_lt; have hb := b.toNat_lt; have hc := c.toNat_lt; have hd := d.toNat_lt
  simp only [UInt32.toNat_or, UInt32.toNat_shiftLeft, UInt8.toNat_toUInt32, UInt32.reduceToNat, Nat.reduceMod,
    Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [← Nat.shiftLeft_eq, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_eq, or_shl _ _ 8 (by omega), or_shl _ _ 16 (by omega),
    or_shl _ _ 24 (by omega)]
  simp only [Nat.shiftLeft_eq]

theorem word8 (lo hi : UInt32) : (lo.toUInt64 ||| (hi.toUInt64 <<< 32)).toNat = lo.toNat + hi.toNat * 2 ^ 32 := by
  have hl := lo.toNat_lt; have hh := hi.toNat_lt
  simp only [UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt32.toNat_toUInt64, UInt64.reduceToNat, Nat.reduceMod,
    Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega), ← Nat.shiftLeft_eq, or_shl _ _ 32 (by omega)]
  simp only [Nat.shiftLeft_eq]

theorem get!_set!_eq' (b : ByteArray) (i j : Nat) (v : UInt8) (hij : i = j) (h : i < b.size) :
    (b.set! i v).get! j = v := by
  subst hij; exact get!_set!_eq b i v h

theorem rd8_write8 (b : ByteArray) (off : Nat) (v : UInt64) (h : off + 8 ≤ b.size) :
    rd .b8 (writeBytesLE b off .b8 v) off = v := by
  show readU64LE (writeBytesLE b off .b8 v) off = v
  have byte : ∀ j, j < 8 → ∃ x : UInt8, (writeBytesLE b off .b8 v).get! j = x := fun j _ => ⟨_, rfl⟩
  have h0 : (writeBytesLE b off .b8 v).get! off = (v &&& 0xFF).toUInt8 := by
    simp only [writeBytesLE]
    rw [get!_set!_ne _ _ _ _ (by omega), get!_set!_ne _ _ _ _ (by omega), get!_set!_ne _ _ _ _ (by omega),
      get!_set!_ne _ _ _ _ (by omega), get!_set!_ne _ _ _ _ (by omega), get!_set!_ne _ _ _ _ (by omega),
      get!_set!_ne _ _ _ _ (by omega), get!_set!_eq' _ _ _ _ (by omega) (by first | omega | (simp only [size_set!]; omega))]
  have h1 : (writeBytesLE b off .b8 v).get! (off + 1) = ((v >>> 8) &&& 0xFF).toUInt8 := by
    simp only [writeBytesLE]
    rw [get!_set!_ne _ _ _ _ (by omega), get!_set!_ne _ _ _ _ (by omega), get!_set!_ne _ _ _ _ (by omega),
      get!_set!_ne _ _ _ _ (by omega), get!_set!_ne _ _ _ _ (by omega), get!_set!_ne _ _ _ _ (by omega),
      get!_set!_eq' _ _ _ _ (by omega) (by first | omega | (simp only [size_set!]; omega))]
  have h2 : (writeBytesLE b off .b8 v).get! (off + 2) = ((v >>> 16) &&& 0xFF).toUInt8 := by
    simp only [writeBytesLE]
    rw [get!_set!_ne _ _ _ _ (by omega), get!_set!_ne _ _ _ _ (by omega), get!_set!_ne _ _ _ _ (by omega),
      get!_set!_ne _ _ _ _ (by omega), get!_set!_ne _ _ _ _ (by omega),
      get!_set!_eq' _ _ _ _ (by omega) (by first | omega | (simp only [size_set!]; omega))]
  have h3 : (writeBytesLE b off .b8 v).get! (off + 3) = ((v >>> 24) &&& 0xFF).toUInt8 := by
    simp only [writeBytesLE]
    rw [get!_set!_ne _ _ _ _ (by omega), get!_set!_ne _ _ _ _ (by omega), get!_set!_ne _ _ _ _ (by omega),
      get!_set!_ne _ _ _ _ (by omega), get!_set!_eq' _ _ _ _ (by omega) (by first | omega | (simp only [size_set!]; omega))]
  have h4 : (writeBytesLE b off .b8 v).get! (off + 4) = ((v >>> 32) &&& 0xFF).toUInt8 := by
    simp only [writeBytesLE]
    rw [get!_set!_ne _ _ _ _ (by omega), get!_set!_ne _ _ _ _ (by omega), get!_set!_ne _ _ _ _ (by omega),
      get!_set!_eq' _ _ _ _ (by omega) (by first | omega | (simp only [size_set!]; omega))]
  have h5 : (writeBytesLE b off .b8 v).get! (off + 4 + 1) = ((v >>> 40) &&& 0xFF).toUInt8 := by
    simp only [writeBytesLE]
    rw [get!_set!_ne _ _ _ _ (by omega), get!_set!_ne _ _ _ _ (by omega),
      get!_set!_eq' _ _ _ _ (by omega) (by first | omega | (simp only [size_set!]; omega))]
  have h6 : (writeBytesLE b off .b8 v).get! (off + 4 + 2) = ((v >>> 48) &&& 0xFF).toUInt8 := by
    simp only [writeBytesLE]
    rw [get!_set!_ne _ _ _ _ (by omega), get!_set!_eq' _ _ _ _ (by omega) (by first | omega | (simp only [size_set!]; omega))]
  have h7 : (writeBytesLE b off .b8 v).get! (off + 4 + 3) = ((v >>> 56) &&& 0xFF).toUInt8 := by
    simp only [writeBytesLE]
    rw [get!_set!_eq' _ _ _ _ (by omega) (by first | omega | (simp only [size_set!]; omega))]
  unfold readU64LE readU32LE
  rw [h0, h1, h2, h3, h4, h5, h6, h7]
  apply UInt64.toNat_inj.mp
  rw [word8, word4, word4, byte0, byteN v 8 8 rfl (by decide), byteN v 16 16 rfl (by decide),
    byteN v 24 24 rfl (by decide), byteN v 32 32 rfl (by decide), byteN v 40 40 rfl (by decide),
    byteN v 48 48 rfl (by decide), byteN v 56 56 rfl (by decide)]
  have := v.toNat_lt
  omega

@[reducible] def withSt (m : GuestMem) (s : ByteArray) : GuestMem :=
  { m with stack := { m.stack with data := s } }

structure Frame (m : GuestMem) (stk : ByteArray) (x10 : UInt64) (fp : Nat) : Prop where
  stD : m.stack.data = stk
  stW : m.stack.writable = true
  at_ : x10.toNat = 0x200000000 + fp
  lo : 4096 ≤ fp
  hi : fp ≤ stk.size

theorem Layout.write {m : GuestMem} {inp stk : ByteArray} {x10 : UInt64} {fp : Nat} (L : Layout m inp)
    (F : Frame m stk x10 fp) (off : Nat) (w : MemWidth) (v : UInt64) :
    Layout (withSt m (writeBytesLE stk off w v)) inp :=
  ⟨L.stackV, by show (writeBytesLE stk off w v).size ≤ _; rw [size_writeBytesLE, ← F.stD]; exact L.stackSz,
    L.inV, L.inD, L.inW⟩

theorem Frame.write {m : GuestMem} {stk : ByteArray} {x10 : UInt64} {fp : Nat}
    (F : Frame m stk x10 fp) (off : Nat) (w : MemWidth) (v : UInt64) :
    Frame (withSt m (writeBytesLE stk off w v)) (writeBytesLE stk off w v) x10 fp :=
  ⟨rfl, F.stW, F.at_, F.lo, by rw [size_writeBytesLE]; exact F.hi⟩

theorem Frame.fp_le {m : GuestMem} {inp stk : ByteArray} {x10 : UInt64} {fp : Nat} (L : Layout m inp)
    (F : Frame m stk x10 fp) : fp ≤ 0x100000000 := by
  have h1 := F.hi; have h2 := L.stackSz; rw [F.stD] at h2; omega

theorem addr_stack (x10 : UInt64) (fp k : Nat) (hat : x10.toNat = 0x200000000 + fp) (hfp : fp ≤ 0x100000000)
    (hk : k ≤ fp) (hk0 : 0 < k) :
    (x10 + UInt64.ofNat (2 ^ 64 - k)).toNat = 0x200000000 + (fp - k) := by
  have hk2 : (UInt64.ofNat (2 ^ 64 - k)).toNat = 2 ^ 64 - k := by
    rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  rw [UInt64.toNat_add, hk2, hat]
  omega

theorem stack_off {m : GuestMem} {inp stk : ByteArray} (L : Layout m inp) (hD : m.stack.data = stk) (len a : UInt64)
    (off : Nat) (ha : a.toNat = 0x200000000 + off) (hb : off + len.toNat ≤ stk.size) :
    m.stack.offsetOf a len = some off := by
  unfold MemRegion.offsetOf
  rw [L.stackV, hD]
  have h1 : a ≥ (0x200000000 : UInt64) := by
    rw [ge_iff_le, UInt64.le_iff_toNat_le]; simp only [UInt64.reduceToNat]; omega
  have h2 : (a - 0x200000000).toNat = off := by
    rw [UInt64.toNat_sub_of_le _ _ h1]; simp only [UInt64.reduceToNat]; omega
  simp only [h1, ite_true, h2]
  simp [hb]

theorem store_stack {m : GuestMem} {inp stk : ByteArray} {x10 : UInt64} {fp : Nat} (L : Layout m inp)
    (F : Frame m stk x10 fp) (d : ByteArray) (w : MemWidth) (a v : UInt64) (off : Nat)
    (ha : a.toNat = 0x200000000 + off) (hb : off + w.bytes.toNat ≤ stk.size) :
    (withIn m d).store w a v = some (withIn (withSt m (writeBytesLE stk off w v)) d) := by
  have ho : (withIn m d).stack.offsetOf a w.bytes = some off := stack_off L F.stD w.bytes a off ha hb
  have hw : (withIn m d).stack.writable = true := F.stW
  have hd : (withIn m d).stack.data = stk := F.stD
  have hw' : m.stack.writable = true := F.stW
  have hd' : m.stack.data = stk := F.stD
  unfold GuestMem.store
  simp only [ho]
  rw [if_pos hw', hd']
  first | rfl | (cases m; rfl)

theorem load_slot {m : GuestMem} {inp stk : ByteArray} {x10 : UInt64} {fp : Nat} (L : Layout m inp)
    (F : Frame m stk x10 fp) (k : Nat) (v : UInt64) (hk : 8 ≤ k ∧ k ≤ 4096) (d : ByteArray) :
    (withIn (withSt m (writeBytesLE stk (fp - k) .b8 v)) d).load .b8 (x10 + UInt64.ofNat (2 ^ 64 - k)) = some v := by
  have hlo := F.lo; have hhi := F.hi
  have ha := addr_stack x10 fp k F.at_ (F.fp_le L) (by omega) (by omega)
  have L' := (L.write F (fp - k) .b8 v).withIn d
  have ho : (withIn (withSt m (writeBytesLE stk (fp - k) .b8 v)) d).stack.offsetOf
      (x10 + UInt64.ofNat (2 ^ 64 - k)) (MemWidth.bytes .b8) = some (fp - k) :=
    stack_off L' rfl _ _ _ ha (by rw [size_writeBytesLE]; show fp - k + 8 ≤ stk.size; omega)
  unfold GuestMem.load
  simp only [ho]
  exact congrArg some (rd8_write8 stk (fp - k) v (by omega))

theorem cu_sub (c : Int64) (k n q : Nat) (hn : (n : Int) ≤ c.toInt) (hk : k + q ≤ n) (hk2 : k < 2 ^ 32) :
    (q : Int) ≤ (c - Int64.ofNat k).toInt := by
  rw [Int64.toInt_sub, Int64.toInt_ofNat_of_lt (by omega)]
  have hc := Int64.toInt_lt c
  simp only [Int.bmod]
  omega

theorem cu_pos0 (c : Int64) (n : Nat) (hn : (n : Int) ≤ c.toInt) (h : 0 < n) : ¬ (c ≤ 0) := by
  intro h'
  rw [Int64.le_iff_toInt_le] at h'
  have h0 : (0 : Int64).toInt = 0 := rfl
  rw [h0] at h'
  omega

theorem cu_next0 (c : Int64) : c - 1 = c - Int64.ofNat 1 := rfl

theorem cu_le (c : Int64) (n q : Nat) (hn : (n : Int) ≤ c.toInt) (h : q ≤ n) : (q : Int) ≤ c.toInt := by
  omega

inductive Out where
  | halt (st : VmState)
  | goes (st : VmState)

def Reaches (prog : VerifiedProgram) (sys : SyscallHandler) (st : VmState) (o : Out) : Prop :=
  ∃ j, ∀ f, runFuel prog sys (f + j) st =
    match o with
    | .halt s => .halt .ok s
    | .goes s => runFuel prog sys f s

theorem Reaches.step {st st' : VmState} {o : Out}
    (h : stepInsn prog sys st = .cont st') (hr : Reaches prog sys st' o) : Reaches prog sys st o := by
  obtain ⟨j, hj⟩ := hr
  exact ⟨j + 1, fun f => run_cont h (hj f)⟩

theorem Reaches.exit {st st' : VmState}
    (h : stepInsn prog sys st = .halt .ok st') : Reaches prog sys st (.halt st') :=
  ⟨1, fun _ => run_halt h⟩

theorem Reaches.here {st : VmState} : Reaches prog sys st (.goes st) :=
  ⟨0, fun _ => rfl⟩

theorem Reaches.split {st : VmState} {b : Bool} {A B : Out}
    (ht : b = true → Reaches prog sys st A) (hf : b = false → Reaches prog sys st B) :
    Reaches prog sys st (bif b then A else B) := by
  cases b
  · exact hf rfl
  · exact ht rfl

theorem Reaches.halts {st s : VmState} (h : Reaches prog sys st (.halt s)) :
    ∃ j, ∀ f, runFuel prog sys (f + j) st = .halt .ok s := h

theorem jcc_flip_eq {a b : UInt64} {t : Bool} (h : evalJcc64 .eq a b = t) : evalJcc64 .ne a b = !t := by
  subst h; rfl

theorem jcc_flip_ne {a b : UInt64} {t : Bool} (h : evalJcc64 .ne a b = t) : evalJcc64 .eq a b = !t := by
  subst h; show (a == b) = !(!(a == b)); cases (a == b) <;> rfl

theorem withIn_self {m : GuestMem} {inp : ByteArray} (L : Layout m inp) : withIn m inp = m := by
  cases m with
  | mk a b c d =>
    have h := L.inD
    simp only at h
    cases d
    simp_all [withIn]

end Bytes
