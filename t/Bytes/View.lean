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

def key (b : ByteArray) (off : Nat) : UInt64 × UInt64 × UInt64 × UInt64 :=
  (rd .b8 b off, rd .b8 b (off + 8), rd .b8 b (off + 16), rd .b8 b (off + 24))

def TOKEN : UInt64 × UInt64 × UInt64 × UInt64 :=
  (0x93a165d7e1f6dd06, 0xac79ebce46e1cbd9, 0x91375b5fed85b41c, 0xa900ff7e85f58c3a)

def TOKEN22 : UInt64 × UInt64 × UInt64 × UInt64 :=
  (0xde8f75eee1f6dd06, 0xdacd6ce4bc5d4218, 0x270db9834dfc1ab6, 0xfc8ba1d828f9bdfe)

end Bytes
