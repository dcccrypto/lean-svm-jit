import Bytes.Step

open LeanSvmJit.Sbpf

namespace Bytes

theorem u64_add_assoc (a b c : UInt64) : a + b + c = a + (b + c) := by
  first
    | exact UInt64.add_assoc a b c
    | (apply UInt64.toNat_inj.mp
       simp only [UInt64.toNat_add]
       omega)

theorem sp_add (x c1 c2 c3 : UInt64) (h : c1 + c2 = c3) : x + c1 + c2 = x + c3 := by
  rw [u64_add_assoc, h]

theorem addr_stack2 (x10 : UInt64) (fp k : Nat) (c1 c2 : UInt64) (h : c1 + c2 = UInt64.ofNat (2 ^ 64 - k))
    (hat : x10.toNat = 0x200000000 + fp) (hfp : fp ≤ 0x100000000) (hk : k ≤ fp) (hk0 : 0 < k) :
    (x10 + c1 + c2).toNat = 0x200000000 + (fp - k) := by
  rw [sp_add x10 c1 c2 _ h]
  exact addr_stack x10 fp k hat hfp hk hk0

theorem rd8_congr (x y : ByteArray) (j : Nat) (h : ∀ i, j ≤ i → i < j + 8 → x.get! i = y.get! i) :
    rd .b8 x j = rd .b8 y j := by
  show readU64LE x j = readU64LE y j
  unfold readU64LE readU32LE
  rw [h j (by omega) (by omega), h (j + 1) (by omega) (by omega), h (j + 2) (by omega) (by omega),
    h (j + 3) (by omega) (by omega), h (j + 4) (by omega) (by omega), h (j + 4 + 1) (by omega) (by omega),
    h (j + 4 + 2) (by omega) (by omega), h (j + 4 + 3) (by omega) (by omega)]

theorem rd8_out (b : ByteArray) (o : Nat) (v : UInt64) (j : Nat) (h : j + 8 ≤ o ∨ o + 8 ≤ j) :
    rd .b8 (writeBytesLE b o .b8 v) j = rd .b8 b j :=
  rd8_congr _ _ j (fun i h1 h2 => get!_writeBytesLE_out b o .b8 v i (by
    have e : (MemWidth.bytes .b8).toNat = 8 := by decide
    rw [e]; omega))

theorem slot_new {m : GuestMem} {stk : ByteArray} {x10 : UInt64} {fp : Nat} (F : Frame m stk x10 fp) (k : Nat)
    (v : UInt64) (hk : 8 ≤ k ∧ k ≤ 4096) : rd .b8 (writeBytesLE stk (fp - k) .b8 v) (fp - k) = v := by
  have h1 := F.lo; have h2 := F.hi
  exact rd8_write8 stk (fp - k) v (by omega)

theorem slot_keep {m : GuestMem} {stk : ByteArray} {x10 : UInt64} {fp : Nat} (F : Frame m stk x10 fp) (k k2 : Nat)
    (v v2 : UInt64) (hk : 8 ≤ k ∧ k ≤ 4096) (hk2 : 8 ≤ k2 ∧ k2 ≤ 4096) (hne : k + 8 ≤ k2 ∨ k2 + 8 ≤ k)
    (h : rd .b8 stk (fp - k) = v) : rd .b8 (writeBytesLE stk (fp - k2) .b8 v2) (fp - k) = v := by
  have h1 := F.lo
  rw [rd8_out stk (fp - k2) v2 (fp - k) (by omega)]
  exact h

theorem load_stack {m : GuestMem} {inp stk : ByteArray} {x10 : UInt64} {fp : Nat} (L : Layout m inp)
    (F : Frame m stk x10 fp) (k : Nat) (v : UInt64) (hk : 8 ≤ k ∧ k ≤ 4096) (h : rd .b8 stk (fp - k) = v)
    (a : UInt64) (ha : a.toNat = 0x200000000 + (fp - k)) (d : ByteArray) :
    (withIn m d).load .b8 a = some v := by
  have hlo := F.lo; have hhi := F.hi
  have hD : (withIn m d).stack.data = stk := F.stD
  have ho : (withIn m d).stack.offsetOf a (MemWidth.bytes .b8) = some (fp - k) :=
    stack_off (L.withIn d) hD _ _ _ ha (by show fp - k + 8 ≤ stk.size; omega)
  have h' : rd .b8 (withIn m d).stack.data (fp - k) = v := by rw [hD]; exact h
  unfold GuestMem.load
  simp only [ho]
  exact congrArg some h'

end Bytes
