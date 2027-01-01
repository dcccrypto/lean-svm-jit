import Bytes.Step

open LeanSvmJit.Sbpf

namespace Bytes

set_option maxRecDepth 65536

inductive Res where

  | ok (r0 : UInt64) (data : ByteArray)

  | err (code custom : UInt64)
  | other (pc : Nat)

def view : Out → Res
  | .halt st => .ok (st.getReg 0) st.mem.input.data
  | .goes st =>
    bif st.pc == 5080 then .err (st.getReg 1) (if st.getReg 1 = 0 then st.getReg 2 else 0) else .other st.pc

theorem view_cond (b : Bool) (A B : Out) : view (bif b then A else B) = bif b then view A else view B := by
  cases b <;> rfl

theorem view_ite (p : Prop) [Decidable p] (A B : Out) : view (if p then A else B) = if p then view A else view B := by
  split <;> rfl

end Bytes
