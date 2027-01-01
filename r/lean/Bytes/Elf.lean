import Bytes.Step

open LeanSvmJit.Sbpf

namespace Bytes

def hexVal (c : Char) : UInt8 :=
  if c.toNat ≥ 97 then (c.toNat - 87).toUInt8 else (c.toNat - 48).toUInt8

def hexBytes (s : String) : ByteArray := Id.run do
  let cs := s.toList.toArray
  let mut out := ByteArray.emptyWithCapacity (cs.size / 2)
  for i in [0:cs.size / 2] do
    out := out.push (hexVal cs[2 * i]! * 16 + hexVal cs[2 * i + 1]!)
  return out

def load (elf : ByteArray) : Except VerifyError VerifiedProgram := do
  let e ← parseElf elf
  verifyProgram e.version e.text e.entryPc

def tableOk (elf : ByteArray) (slots entry : Nat) (l : List (Nat × Insn)) : Bool :=
  match load elf with
  | .ok p => decide (p.version = .v0) && decide (p.numSlots = slots) && decide (p.entryPc = entry) &&
      l.all (fun x => decide (p.insns[x.1]! = some x.2))
  | .error _ => false

theorem mem_of_lookup : ∀ (l : List (Nat × Insn)) (pc : Nat) (i : Insn), l.lookup pc = some i → (pc, i) ∈ l := by
  intro l
  induction l with
  | nil => intro pc i h; simp [List.lookup] at h
  | cons x xs ih =>
    intro pc i h
    obtain ⟨k, v⟩ := x
    by_cases hk : pc = k
    · subst hk
      simp [List.lookup] at h
      subst h
      exact List.mem_cons_self
    · have hb : (pc == k) = false := by simpa using hk
      simp only [List.lookup, hb] at h
      exact List.mem_cons_of_mem _ (ih pc i h)

theorem tableOk_elim {elf : ByteArray} {slots entry : Nat} {l : List (Nat × Insn)}
    (h : tableOk elf slots entry l = true) :
    ∃ p, load elf = .ok p ∧ p.version = .v0 ∧ p.numSlots = slots ∧ p.entryPc = entry ∧
      ∀ pc i, l.lookup pc = some i → p.insns[pc]! = some i := by
  unfold tableOk at h
  split at h
  · rename_i p hp
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    obtain ⟨⟨⟨hv, hn⟩, he⟩, hall⟩ := h
    refine ⟨p, hp, hv, hn, he, ?_⟩
    intro pc i hl
    exact hall (pc, i) (mem_of_lookup l pc i hl)
  · exact absurd h (by simp)

end Bytes
