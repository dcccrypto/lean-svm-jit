import Bytes.TransferChecked
import Bytes.View

open LeanSvmJit.Sbpf Bytes Bytes.Token

namespace Bytes.TransferChecked

set_option maxRecDepth 65536

def pad (inp : ByteArray) : UInt64 := (rd .b8 inp 31520 + 7) &&& 0xfffffffffffffff8

def amount (inp : ByteArray) : UInt64 := rd .b8 inp ((pad inp).toNat + 41785)

def decimals (inp : ByteArray) : UInt64 := rd .b1 inp ((pad inp).toNat + 41793)

def moved (inp d : ByteArray) : ByteArray :=
  let d1 := writeBytesLE d 160 .b8 (rd .b8 inp 160 - amount inp)
  let d2 := writeBytesLE d1 21088 .b8 (rd .b8 d1 21088 + amount inp)
  if rd .b1 d2 205 ≠ 1 then d2
  else
    let d3 := writeBytesLE d2 80 .b8 (rd .b8 d2 80 - amount inp)
    writeBytesLE d3 21008 .b8 (rd .b8 d3 21008 + amount inp)

def finish (inp d : ByteArray) : Res :=
  if amount inp = 0 then
    if key d 48 = TOKEN ∧ key d 20976 = TOKEN then .ok 0 d else .err 6 0
  else .ok 0 (moved inp d)

def isMultisig (inp : ByteArray) : Prop :=
  rd .b8 inp 31520 = 355 ∧ (key inp 31480 = TOKEN22 ∨ key inp 31480 = TOKEN)

instance (inp : ByteArray) : Decidable (isMultisig inp) := by unfold isMultisig; infer_instance

def withAuthority (inp : ByteArray) (k : Res) : Res :=
  if isMultisig inp then
    if rd .b1 inp 31530 ≠ 1 then (if rd .b1 inp 31530 ≠ 0 then .err 3 0 else .err 9 0)
    else if rd .b1 inp 31528 = 0 then k else .err 7 0
  else if rd .b1 inp 31441 = 0 then .err 7 0 else k

def delegateUsed (inp : ByteArray) : ByteArray :=
  let d1 := writeBytesLE inp 217 .b8 (rd .b8 inp 217 - amount inp)
  if rd .b8 inp 217 ≠ amount inp then d1 else writeBytesLE d1 168 .b1 0

def delegateSpend (inp : ByteArray) : Res :=
  if rd .b8 inp 217 < amount inp then .err 0 1 else finish inp (delegateUsed inp)

def delegatePath (inp : ByteArray) : Res := withAuthority inp (delegateSpend inp)

def ownerPath (inp : ByteArray) : Res :=
  if key inp 128 ≠ key inp 31448 then .err 0 4 else withAuthority inp (finish inp inp)

def transferCheckedSpec (inp : ByteArray) : Res :=
  if rd .b1 inp 204 > 2 then .err 3 0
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
  else if rd .b1 inp 168 = 1 ∧ key inp 172 = key inp 31448 then delegatePath inp
  else ownerPath inp

theorem v5078 (m : GuestMem) (inp : ByteArray) (c : Int64) (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 : UInt64) (d : ByteArray) :
    view (blk5078 m inp c x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 d) = .err x6 (if x6 = 0 then x7 else 0) := rfl

theorem v3798 (m : GuestMem) (inp : ByteArray) (c : Int64) (x1 x2 x3 x4 x5 x6 x7 x10 : UInt64) (d : ByteArray) :
    view (blk3798 m inp c x1 x2 x3 x4 x5 x6 x7 x10 d) = .ok 0 d := rfl

theorem v5471 (m : GuestMem) (inp : ByteArray) (c : Int64) (x0 x2 x3 x4 x5 x6 x8 x9 x10 : UInt64) :
    view (blk5471 m inp c x0 x2 x3 x4 x5 x6 x8 x9 x10) = .err 9 0 := rfl

theorem v5915 (m : GuestMem) (inp : ByteArray) (c : Int64) (x3 x6 x8 x9 x10 : UInt64) :
    view (blk5915 m inp c x3 x6 x8 x9 x10) = .err 0 3 := rfl

theorem v6905 (m : GuestMem) (inp : ByteArray) (c : Int64) (x0 x3 x4 x5 x10 : UInt64) :
    view (blk6905 m inp c x0 x3 x4 x5 x10) = .err 3 0 := rfl

theorem v6160 (m : GuestMem) (inp : ByteArray) (c : Int64) (x0 x1 x2 x3 x4 x5 x6 x7 x10 : UInt64) (d : ByteArray) :
    view (blk6160 m inp c x0 x1 x2 x3 x4 x5 x6 x7 x10 d) = .err x6 (if x6 = 0 then x7 else 0) := rfl

theorem v6159 (m : GuestMem) (inp : ByteArray) (c : Int64) (x0 x3 x4 x5 x7 x10 : UInt64) :
    view (blk6159 m inp c x0 x3 x4 x5 x7 x10) = .err 7 0 := rfl

macro "unblock2" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp only [view_cond, view_ite, evalJcc64, Bool.cond_eq_ite, key, TOKEN, TOKEN22, Prod.mk.injEq, amount, pad, $ls,*])

theorem v5880 (m : GuestMem) (inp : ByteArray) (c : Int64) (x0 x3 x4 x5 x7 x10 : UInt64) (d : ByteArray) :
    view (blk5880 m inp c x0 x3 x4 x5 x7 x10 d)
      = if key d 48 = TOKEN ∧ key d 20976 = TOKEN then .ok 0 d else .err 6 0 := by
  unblock2 [blk5880, v6160, v3798]
  repeat' split
  all_goals simp_all

theorem v5446 (m : GuestMem) (inp : ByteArray) (c : Int64) (x0 x3 x4 x5 x7 x10 : UInt64) (d : ByteArray) :
    view (blk5446 m inp c x0 x3 x4 x5 x7 x10 d) = .ok 0 (moved inp d) := by
  unblock2 [blk5446, v3798, moved]
  repeat' split
  all_goals simp_all

theorem v5445 (m : GuestMem) (inp : ByteArray) (c : Int64) (x0 x3 x4 x10 : UInt64) :
    view (blk5445 m inp c x0 x3 x4 x10) = finish inp inp := by
  rw [blk5445, view_cond, v5880, v5446]
  unblock2 [finish]
  repeat' split
  all_goals simp_all

def signed (inp : ByteArray) (k : Res) : Res := if rd .b1 inp 31441 = 0 then .err 7 0 else k

def multisig (inp : ByteArray) (k : Res) : Res :=
  if rd .b1 inp 31530 ≠ 1 then (if rd .b1 inp 31530 ≠ 0 then .err 3 0 else .err 9 0)
  else if rd .b1 inp 31528 = 0 then k else .err 7 0

theorem v5443 (m : GuestMem) (inp : ByteArray) (c : Int64) (x0 x3 x4 x10 : UInt64) :
    view (blk5443 m inp c x0 x3 x4 x10) = signed inp (finish inp inp) := by
  rw [blk5443, view_cond, v6159, v5445]
  unblock2 [signed]
  repeat' split
  all_goals simp_all

theorem v6903 (m : GuestMem) (inp : ByteArray) (c : Int64) (x0 x5 x7 x10 : UInt64) :
    view (blk6903 m inp c x0 x5 x7 x10) = if rd .b1 inp 31530 ≠ 0 then .err 3 0 else .err 9 0 := by
  rw [blk6903, view_cond, v5471, v6905]
  unblock2 []
  repeat' split
  all_goals simp_all

theorem v6445 (m : GuestMem) (inp : ByteArray) (c : Int64) (x0 x4 x10 : UInt64) :
    view (blk6445 m inp c x0 x4 x10) = multisig inp (finish inp inp) := by
  rw [blk6445, view_cond, view_cond, v6903, v5445, v6159]
  unblock2 [multisig]
  repeat' split
  all_goals simp_all

theorem withAuthority_eq (inp : ByteArray) (k : Res) :
    withAuthority inp k = if isMultisig inp then multisig inp k else signed inp k := rfl

theorem v5204 (m : GuestMem) (inp : ByteArray) (c : Int64) (x0 x3 x10 : UInt64) :
    view (blk5204 m inp c x0 x3 x10) = ownerPath inp := by
  unblock2 [blk5204, v5078, v5443, v6445]
  repeat' split
  all_goals simp_all [ownerPath, withAuthority_eq, isMultisig, key, TOKEN, TOKEN22]

theorem v5879 (m : GuestMem) (inp : ByteArray) (c : Int64) (x10 : UInt64) (d : ByteArray) :
    view (blk5879 m inp c x10 d) = finish inp d := by
  rw [blk5879, view_cond, v5880, v5446]
  unblock2 [finish]
  repeat' split
  all_goals simp_all

theorem v5871 (m : GuestMem) (inp : ByteArray) (c : Int64) (x3 x4 x10 : UInt64) :
    view (blk5871 m inp c x3 x4 x10) = delegateSpend inp := by
  unblock2 [blk5871, v5078, v5879]
  repeat' split
  all_goals simp_all [-UInt64.not_lt, delegateSpend, delegateUsed, amount, pad]

theorem v5869 (m : GuestMem) (inp : ByteArray) (c : Int64) (x3 x4 x10 : UInt64) :
    view (blk5869 m inp c x3 x4 x10) = signed inp (delegateSpend inp) := by
  rw [blk5869, view_cond, v6159, v5871]
  unblock2 [signed]
  repeat' split
  all_goals simp_all

theorem v6898 (m : GuestMem) (inp : ByteArray) (c : Int64) (x4 x10 : UInt64) :
    view (blk6898 m inp c x4 x10) = multisig inp (delegateSpend inp) := by
  rw [blk6898, view_cond, view_cond, v6903, v5871, v6159]
  unblock2 [multisig]
  repeat' split
  all_goals simp_all

theorem v315 (m : GuestMem) (inp : ByteArray) (c : Int64) (x10 : UInt64) :
    view (blk315 m inp c x10) = delegatePath inp := by
  unblock2 [blk315, v5869, v6898]
  repeat' split
  all_goals simp_all [delegatePath, withAuthority_eq, isMultisig, key, TOKEN, TOKEN22]

def authPath (inp : ByteArray) : Res :=
  if rd .b1 inp 168 = 1 ∧ key inp 172 = key inp 31448 then delegatePath inp else ownerPath inp

theorem v301 (m : GuestMem) (inp : ByteArray) (c : Int64) (x10 : UInt64) :
    view (blk301 m inp c x10) = authPath inp := by
  unblock2 [blk301, v5204, v315]
  repeat' split
  all_goals simp_all [authPath, key]

def mintOk (inp : ByteArray) : Res :=
  if rd .b1 inp 10645 ≠ 1 then (if rd .b1 inp 10645 ≠ 0 then .err 3 0 else .err 9 0)
  else if decimals inp ≠ rd .b1 inp 10644 then .err 0 18
  else authPath inp

theorem v295 (m : GuestMem) (inp : ByteArray) (c : Int64) (x10 : UInt64) :
    view (blk295 m inp c x10) = mintOk inp := by
  unblock2 [blk295, v6905, v5471, v5078, v301]
  repeat' split
  all_goals simp_all [mintOk, decimals, pad]

def mintPath (inp : ByteArray) : Res :=
  if key inp 96 ≠ key inp 21024 then .err 0 3
  else if key inp 10520 ≠ key inp 96 then .err 0 3
  else mintOk inp

theorem v272 (m : GuestMem) (inp : ByteArray) (c : Int64) (stk : ByteArray) (fp : Nat) (x0 x8 x9 x10 : UInt64) :
    view (blk272 m inp c stk fp x0 x8 x9 x10) = mintPath inp := by
  unblock2 [blk272, v5915, v5078, v295]
  repeat' split
  all_goals simp_all [mintPath, key]

theorem v254 (m : GuestMem) (inp : ByteArray) (c : Int64) (stk : ByteArray) (fp : Nat)
    (x0 x3 x6 x7 x8 x9 x10 : UInt64) :
    view (blk254 m inp c stk fp x0 x3 x6 x7 x8 x9 x10) = transferCheckedSpec inp := by
  unblock2 [blk254, v5078, v5471, v272]
  repeat' split
  all_goals simp_all [-UInt64.not_lt, transferCheckedSpec, mintPath, mintOk, authPath, amount, pad]

theorem blk225_is_transfer_checked (m : GuestMem) (inp : ByteArray) (c : Int64) (stk : ByteArray) (fp : Nat)
    (x0 x2 x3 x4 x5 x6 x7 x8 x9 x10 : UInt64) :
    view (blk225 m inp c stk fp x0 x2 x3 x4 x5 x6 x7 x8 x9 x10) = transferCheckedSpec inp := by
  rw [blk225, v254]

theorem transfer_checked_on_mainnet (sys : SyscallHandler) (m : GuestMem) (inp : ByteArray) (c : Int64)
    (stk : ByteArray) (fp : Nat) (x0 x2 x3 x4 x5 x6 x7 x8 x9 x10 : UInt64)
    (L : Layout m inp) (F : Frame m stk x10 fp) (hc : (153 : Int) ≤ c.toInt) (G : Guard inp) :
    ∃ prog o, load elf = .ok prog ∧ prog.entryPc = 225 ∧
      Reaches prog sys (mkSt x0 0x400000000 x2 x3 x4 x5 x6 x7 x8 x9 x10 225 c #[] m) o ∧
      view o = transferCheckedSpec inp := by
  obtain ⟨p, hp, he, hr⟩ := entry_ok sys m inp c stk fp x0 x2 x3 x4 x5 x6 x7 x8 x9 x10 L F hc G
  exact ⟨p, _, hp, he, hr, blk225_is_transfer_checked m inp c stk fp x0 x2 x3 x4 x5 x6 x7 x8 x9 x10⟩

end Bytes.TransferChecked
