import Bytes.TransferCheckedSelf
import Bytes.Move

open LeanSvmJit.Sbpf Bytes Bytes.Token Bytes.Move
open Bytes.TransferChecked (g_w1 r64_congr r64_w8)

namespace Bytes.TransferCheckedSelf

set_option maxRecDepth 65536

def amount (inp : ByteArray) : UInt64 := rd .b8 inp 31457

def decimals (inp : ByteArray) : UInt64 := rd .b1 inp 31465

def signed (inp : ByteArray) (k : Res) : Res := if rd .b1 inp 9 = 0 then .err 7 0 else k

def delegatePath (inp : ByteArray) : Res := signed inp (delegateSpend (amount inp) inp)

def ownerPath (inp : ByteArray) : Res :=
  if key inp 128 ≠ key inp 16 then .err 0 4 else signed inp (finish (amount inp) inp inp)

def transferCheckedSelfSpec (inp : ByteArray) : Res :=
  if rd .b8 inp 31448 + 0xffffffffffffffff < 9 then .err 0 12
  else if rd .b1 inp 204 > 2 then .err 3 0
  else if rd .b1 inp 204 = 0 then .err 9 0
  else if rd .b1 inp 21132 > 2 then .err 3 0
  else if rd .b1 inp 21132 = 0 then .err 9 0
  else if rd .b1 inp 204 = 2 then .err 0 17
  else if rd .b1 inp 21132 = 2 then .err 0 17
  else if rd .b8 inp 160 < amount inp then .err 0 1
  else if key inp 96 ≠ key inp 21024 then .err 0 3
  else if key inp 10520 ≠ key inp 96 then .err 0 3
  else if rd .b1 inp 10645 ≠ 1 then (if rd .b1 inp 10645 ≠ 0 then .err 3 0 else .err 9 0)
  else if decimals inp ≠ rd .b1 inp 10644 then .err 0 18
  else if rd .b1 inp 168 = 1 ∧ key inp 172 = key inp 16 then delegatePath inp
  else ownerPath inp

def viewS : Out → Res
  | .halt st => .ok (st.getReg 0) st.mem.input.data
  | .goes st =>
    bif st.pc == 3794 then .err (st.getReg 1) (if st.getReg 1 = 0 then st.getReg 2 else 0) else .other st.pc

theorem viewS_cond (b : Bool) (A B : Out) : viewS (bif b then A else B) = bif b then viewS A else viewS B := by
  cases b <;> rfl

theorem viewS_ite (p : Prop) [Decidable p] (A B : Out) :
    viewS (if p then A else B) = if p then viewS A else viewS B := by
  split <;> rfl

def ret (kind custom : UInt64) (d : ByteArray) : Res :=
  if (kind <<< (32 &&& 63)) >>> (32 &&& 63) = 26 then .ok 0 d else .err kind (if kind = 0 then custom else 0)

theorem ret_ok (k : UInt64) (d : ByteArray) : ret 26 k d = .ok 0 d := by
  first
    | rfl
    | (unfold ret; exact if_pos (by decide))
    | simp [ret]

theorem ret_tok (n : UInt64) (d : ByteArray) : ret 0 n d = .err 0 n := by
  first
    | rfl
    | (unfold ret; rw [if_neg (by decide), if_pos rfl])
    | simp [ret]

theorem ret_3 (k : UInt64) (d : ByteArray) : ret 3 k d = .err 3 0 := by
  first
    | rfl
    | (unfold ret; rw [if_neg (by decide), if_neg (by decide)])
    | simp [ret]

theorem ret_6 (k : UInt64) (d : ByteArray) : ret 6 k d = .err 6 0 := by
  first
    | rfl
    | (unfold ret; rw [if_neg (by decide), if_neg (by decide)])
    | simp [ret]

theorem ret_7 (k : UInt64) (d : ByteArray) : ret 7 k d = .err 7 0 := by
  first
    | rfl
    | (unfold ret; rw [if_neg (by decide), if_neg (by decide)])
    | simp [ret]

theorem ret_9 (k : UInt64) (d : ByteArray) : ret 9 k d = .err 9 0 := by
  first
    | rfl
    | (unfold ret; rw [if_neg (by decide), if_neg (by decide)])
    | simp [ret]

theorem v4356 (m : GuestMem) (inp : ByteArray) (c : Int64) (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 : UInt64)
    (d : ByteArray) : viewS (blk4356 m inp c x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 d) = ret x8 x9 d := by
  unfold blk4356 ret
  rw [viewS_cond]
  cases h : evalJcc64 .eq ((x8 <<< (32 &&& 63)) >>> (32 &&& 63)) (26)
  · have hne : ¬ ((x8 <<< (32 &&& 63)) >>> (32 &&& 63) = 26) := by
      first
        | exact ne_of_beq_false h
        | simpa [evalJcc64] using h
    first
      | (rw [if_neg hne]; rfl)
      | rw [if_neg hne]
  · have he : (x8 <<< (32 &&& 63)) >>> (32 &&& 63) = 26 := by
      first
        | exact eq_of_beq h
        | simpa [evalJcc64] using h
    first
      | (rw [if_pos he]; rfl)
      | rw [if_pos he]

theorem v4355 (m : GuestMem) (inp : ByteArray) (c : Int64) (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 : UInt64)
    (d : ByteArray) : viewS (blk4355 m inp c x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 d) = ret x8 x6 d := by
  rw [blk4355, v4356]

theorem v4354 (m : GuestMem) (inp : ByteArray) (c : Int64) (x1 x3 x5 x6 x9 x10 : UInt64) :
    viewS (blk4354 m inp c x1 x3 x5 x6 x9 x10) = .err 3 0 := by
  rw [blk4354, v4355, ret_3]

theorem v5801 (m : GuestMem) (inp : ByteArray) (c : Int64) (x1 x3 x5 x6 x9 x10 : UInt64) :
    viewS (blk5801 m inp c x1 x3 x5 x6 x9 x10) = .err 9 0 := by
  rw [blk5801, v4355, ret_9]

theorem v5085 (m : GuestMem) (inp : ByteArray) (c : Int64) (x6 x10 : UInt64) :
    viewS (blk5085 m inp c x6 x10) = .err 0 17 := by
  rw [blk5085, v4355, ret_tok]

theorem v5921 (m : GuestMem) (inp : ByteArray) (c : Int64) (x1 x2 x7 x8 x10 : UInt64) :
    viewS (blk5921 m inp c x1 x2 x7 x8 x10) = .err 0 4 := by
  rw [blk5921, v4355, ret_tok]

theorem v7166 (m : GuestMem) (inp : ByteArray) (c : Int64) (x2 x6 x7 x8 x10 : UInt64) :
    viewS (blk7166 m inp c x2 x6 x7 x8 x10) = .err 7 0 := by
  rw [blk7166, v4355, ret_7]

theorem v7116 (m : GuestMem) (inp : ByteArray) (c : Int64) (x0 x1 x2 x6 x7 x10 : UInt64) (d : ByteArray) :
    viewS (blk7116 m inp c x0 x1 x2 x6 x7 x10 d) = .err 6 0 := by
  rw [blk7116, v4355, ret_6]

theorem v6597 (m : GuestMem) (inp : ByteArray) (c : Int64) (x0 x1 x2 x4 x6 x7 x10 : UInt64) (d : ByteArray) :
    viewS (blk6597 m inp c x0 x1 x2 x4 x6 x7 x10 d) = .ok 0 d := by
  rw [blk6597, v4355, ret_ok]

macro "unblockS" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp only [viewS_cond, viewS_ite, evalJcc64, Bool.cond_eq_ite, key, TOKEN, Prod.mk.injEq, amount,
    v4355, ret_ok, ret_tok, ret_3, ret_9, $ls,*])

theorem v6963 (m : GuestMem) (inp : ByteArray) (c : Int64) (x0 x2 x6 x7 x10 : UInt64) (d : ByteArray) :
    viewS (blk6963 m inp c x0 x2 x6 x7 x10 d)
      = if key d 48 = TOKEN ∧ key d 20976 = TOKEN then .ok 0 d else .err 6 0 := by
  unblockS [blk6963, v7116]
  repeat' split
  all_goals simp_all

theorem v6576 (m : GuestMem) (inp : ByteArray) (c : Int64) (x0 x1 x2 x6 x7 x10 : UInt64) (d : ByteArray)
    (hd : rd .b8 d 21016 = 165) :
    viewS (blk6576 m inp c x0 x1 x2 x6 x7 x10 d) = .ok 0 (moved (amount inp) inp d) := by
  have h1 : rd .b8 (writeBytesLE d 160 .b8 (rd .b8 inp 160 - rd .b8 inp 31457)) 21016 = 165 :=
    (r64_w8 d 160 _ 21016 (by omega)).trans hd
  unblockS [blk6576, v6597, moved]
  repeat' split
  all_goals simp_all

theorem v6961 (m : GuestMem) (inp : ByteArray) (c : Int64) (x1 x7 x10 : UInt64) (d : ByteArray)
    (hd : rd .b8 d 21016 = 165) :
    viewS (blk6961 m inp c x1 x7 x10 d) = finish (amount inp) inp d := by
  rw [blk6961, viewS_cond, v6576 m inp _ _ _ _ _ _ _ d hd, v6963]
  unblockS [finish]
  repeat' split
  all_goals simp_all

theorem v6404 (m : GuestMem) (inp : ByteArray) (c : Int64) (x2 x7 x8 x10 : UInt64)
    (hq : rd .b8 inp 21016 = 165) : viewS (blk6404 m inp c x2 x7 x8 x10) = ownerPath inp := by
  have k := fun (c : Int64) (x0 x1 x2 x6 x7 x10 : UInt64) => v6576 m inp c x0 x1 x2 x6 x7 x10 inp hq
  unblockS [blk6404, v5921, v7166, v6963, k, ownerPath, signed, finish]
  repeat' split
  all_goals simp_all

def authPath (inp : ByteArray) : Res :=
  if rd .b1 inp 168 = 1 ∧ key inp 172 = key inp 16 then delegatePath inp else ownerPath inp

theorem v6351 (m : GuestMem) (inp : ByteArray) (c : Int64) (x10 : UInt64) (hq : rd .b8 inp 21016 = 165) :
    viewS (blk6351 m inp c x10) = authPath inp := by
  have hu1 : rd .b8 (writeBytesLE inp 217 .b8 (rd .b8 inp 217 - rd .b8 inp 31457)) 21016 = 165 :=
    (r64_w8 inp 217 _ 21016 (by omega)).trans hq
  have hu2 : rd .b8 (writeBytesLE (writeBytesLE inp 217 .b8 (rd .b8 inp 217 - rd .b8 inp 31457)) 168 .b1 0)
      21016 = 165 :=
    (r64_congr _ (writeBytesLE inp 217 .b8 (rd .b8 inp 217 - rd .b8 inp 31457)) 21016
      (fun i _ _ => g_w1 _ 168 _ i (by omega))).trans hu1
  have k1 := fun (c : Int64) (x2 x7 x8 x10 : UInt64) => v6404 m inp c x2 x7 x8 x10 hq
  have k2 := fun (c : Int64) (x1 x7 x10 : UInt64) => v6961 m inp c x1 x7 x10 _ hu1
  have k3 := fun (c : Int64) (x1 x7 x10 : UInt64) => v6961 m inp c x1 x7 x10 _ hu2
  unblockS [blk6351, k1, k2, k3, v7166]
  repeat' split
  all_goals simp_all [-UInt64.not_lt, authPath, delegatePath, signed, delegateSpend, delegateUsed, amount, key]

def mintOk (inp : ByteArray) : Res :=
  if rd .b1 inp 10645 ≠ 1 then (if rd .b1 inp 10645 ≠ 0 then .err 3 0 else .err 9 0)
  else if decimals inp ≠ rd .b1 inp 10644 then .err 0 18
  else authPath inp

theorem v5268 (m : GuestMem) (inp : ByteArray) (c : Int64) (x10 : UInt64) (hq : rd .b8 inp 21016 = 165) :
    viewS (blk5268 m inp c x10) = mintOk inp := by
  have k := fun (c : Int64) (x10 : UInt64) => v6351 m inp c x10 hq
  unblockS [blk5268, k]
  repeat' split
  all_goals simp_all [mintOk, decimals]

def mintPath (inp : ByteArray) : Res :=
  if key inp 96 ≠ key inp 21024 then .err 0 3
  else if key inp 10520 ≠ key inp 96 then .err 0 3
  else mintOk inp

theorem v5237 (m : GuestMem) (inp : ByteArray) (c : Int64) (stk : ByteArray) (fp : Nat) (x6 x10 : UInt64)
    (hq : rd .b8 inp 21016 = 165) : viewS (blk5237 m inp c stk fp x6 x10) = mintPath inp := by
  have k := fun (m : GuestMem) (c : Int64) (x10 : UInt64) => v5268 m inp c x10 hq
  unblockS [blk5237, k]
  repeat' split
  all_goals simp_all [mintPath, key]

theorem cond_ge {α : Type} (a b : UInt64) (X Y : α) :
    (bif evalJcc64 .ge a b then X else Y) = bif evalJcc64 .lt a b then Y else X := by
  have e : evalJcc64 .ge a b = !evalJcc64 .lt a b := by
    show decide (a ≥ b) = !decide (a < b)
    by_cases h : a < b
    · have h2 : ¬ a ≥ b := fun h3 => absurd h (UInt64.not_lt.mpr h3)
      first
        | (rw [decide_eq_true h, decide_eq_false h2]; rfl)
        | rw [decide_eq_true h, decide_eq_false h2]
        | simp [h, h2]
    · have h2 : a ≥ b := UInt64.not_lt.mp h
      first
        | (rw [decide_eq_false h, decide_eq_true h2]; rfl)
        | rw [decide_eq_false h, decide_eq_true h2]
        | simp [h, h2]
  rw [e]
  cases evalJcc64 .lt a b <;> rfl

theorem v3883 (m : GuestMem) (inp : ByteArray) (c : Int64) (stk : ByteArray) (fp : Nat) (x2 x6 x10 : UInt64)
    (hq : rd .b8 inp 21016 = 165) :
    viewS (blk3883 m inp c stk fp x2 x6 x10) = transferCheckedSelfSpec inp := by
  have k := fun (m : GuestMem) (c : Int64) (stk : ByteArray) (x6 x10 : UInt64) =>
    v5237 m inp c stk fp x6 x10 hq
  simp only [blk3883, cond_ge]
  unblockS [v4356, v4354, v5801, v5085, k]
  repeat' split
  all_goals simp_all [-UInt64.not_lt, transferCheckedSelfSpec, mintPath, mintOk, authPath, amount]

theorem blk225_is_transfer_checked_self (m : GuestMem) (inp : ByteArray) (c : Int64) (stk : ByteArray) (fp : Nat)
    (x0 x2 x3 x4 x5 x6 x7 x8 x9 x10 : UInt64) (G : Guard inp) :
    viewS (blk225 m inp c stk fp x0 x2 x3 x4 x5 x6 x7 x8 x9 x10) = transferCheckedSelfSpec inp := by
  rw [blk225, v3883 _ inp _ _ fp _ _ _ G.hq6]

theorem transfer_checked_self_on_mainnet (sys : SyscallHandler) (m : GuestMem) (inp : ByteArray) (c : Int64)
    (stk : ByteArray) (fp : Nat) (x0 x2 x3 x4 x5 x6 x7 x8 x9 x10 : UInt64)
    (L : Layout m inp) (F : Frame m stk x10 fp) (hc : (218 : Int) ≤ c.toInt) (G : Guard inp) :
    ∃ prog o, load elf = .ok prog ∧ prog.entryPc = 225 ∧
      Reaches prog sys (mkSt x0 0x400000000 x2 x3 x4 x5 x6 x7 x8 x9 x10 225 c #[] m) o ∧
      viewS o = transferCheckedSelfSpec inp := by
  obtain ⟨p, hp, he, hr⟩ := entry_ok sys m inp c stk fp x0 x2 x3 x4 x5 x6 x7 x8 x9 x10 L F hc G
  exact ⟨p, _, hp, he, hr, blk225_is_transfer_checked_self m inp c stk fp x0 x2 x3 x4 x5 x6 x7 x8 x9 x10 G⟩

end Bytes.TransferCheckedSelf
