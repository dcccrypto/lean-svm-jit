import Bytes.Transfer
import Bytes.View

open LeanSvmJit.Sbpf Bytes Bytes.Token

namespace Bytes.Transfer

set_option maxRecDepth 65536

def key (b : ByteArray) (off : Nat) : UInt64 × UInt64 × UInt64 × UInt64 :=
  (rd .b8 b off, rd .b8 b (off + 8), rd .b8 b (off + 16), rd .b8 b (off + 24))

def TOKEN : UInt64 × UInt64 × UInt64 × UInt64 :=
  (0x93a165d7e1f6dd06, 0xac79ebce46e1cbd9, 0x91375b5fed85b41c, 0xa900ff7e85f58c3a)

def TOKEN22 : UInt64 × UInt64 × UInt64 × UInt64 :=
  (0xde8f75eee1f6dd06, 0xdacd6ce4bc5d4218, 0x270db9834dfc1ab6, 0xfc8ba1d828f9bdfe)

def pad (inp : ByteArray) : UInt64 := (rd .b8 inp 21096 + 7) &&& 0xfffffffffffffff8

def amount (inp : ByteArray) : UInt64 := rd .b8 inp ((pad inp).toNat + 31361)

def moved (inp d : ByteArray) : ByteArray :=
  let d1 := writeBytesLE d 160 .b8 (rd .b8 inp 160 - amount inp)
  let d2 := writeBytesLE d1 10664 .b8 (rd .b8 d1 10664 + amount inp)
  if rd .b1 d2 205 ≠ 1 then d2
  else
    let d3 := writeBytesLE d2 80 .b8 (rd .b8 d2 80 - amount inp)
    writeBytesLE d3 10584 .b8 (rd .b8 d3 10584 + amount inp)

def finish (inp d : ByteArray) : Res :=
  if amount inp = 0 then
    if key d 48 = TOKEN ∧ key d 10552 = TOKEN then .ok 0 d else .err 6 0
  else .ok 0 (moved inp d)

def isMultisig (inp : ByteArray) : Prop :=
  rd .b8 inp 21096 = 355 ∧ (key inp 21056 = TOKEN22 ∨ key inp 21056 = TOKEN)

instance (inp : ByteArray) : Decidable (isMultisig inp) := by unfold isMultisig; infer_instance

def withAuthority (inp : ByteArray) (k : Res) : Res :=
  if isMultisig inp then
    if rd .b1 inp 21106 ≠ 1 then (if rd .b1 inp 21106 ≠ 0 then .err 3 0 else .err 9 0)
    else if rd .b1 inp 21104 = 0 then k else .err 7 0
  else if rd .b1 inp 21017 = 0 then .err 7 0 else k

def delegateUsed (inp : ByteArray) : ByteArray :=
  let d1 := writeBytesLE inp 217 .b8 (rd .b8 inp 217 - amount inp)
  if rd .b8 inp 217 ≠ amount inp then d1 else writeBytesLE d1 168 .b1 0

def delegateSpend (inp : ByteArray) : Res :=
  if rd .b8 inp 217 < amount inp then .err 0 1 else finish inp (delegateUsed inp)

def delegatePath (inp : ByteArray) : Res := withAuthority inp (delegateSpend inp)

def ownerPath (inp : ByteArray) : Res :=
  if key inp 128 ≠ key inp 21024 then .err 0 4 else withAuthority inp (finish inp inp)

def transferSpec (inp : ByteArray) : Res :=
  if rd .b1 inp 204 > 2 then .err 3 0
  else if rd .b1 inp 204 = 0 then .err 9 0
  else if rd .b1 inp 10708 > 2 then .err 3 0
  else if rd .b1 inp 10708 = 0 then .err 9 0
  else if rd .b1 inp 204 = 2 then .err 0 17
  else if rd .b1 inp 10708 = 2 then .err 0 17
  else if rd .b8 inp 160 < amount inp then .err 0 1
  else if key inp 96 ≠ key inp 10600 then .err 0 3
  else if rd .b1 inp 168 = 1 ∧ key inp 172 = key inp 21024 then delegatePath inp
  else ownerPath inp

theorem v5078 (m : GuestMem) (inp : ByteArray) (c : Int64) (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 : UInt64) (d : ByteArray) :
    view (blk5078 m inp c x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 d) = .err x6 (if x6 = 0 then x7 else 0) := rfl

theorem v3798 (m : GuestMem) (inp : ByteArray) (c : Int64) (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 : UInt64) (d : ByteArray) :
    view (blk3798 m inp c x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 d) = .ok 0 d := rfl

theorem v5471 (m : GuestMem) (inp : ByteArray) (c : Int64) (x0 x2 x3 x4 x5 x8 x9 x10 : UInt64) :
    view (blk5471 m inp c x0 x2 x3 x4 x5 x8 x9 x10) = .err 9 0 := rfl

theorem v5077 (m : GuestMem) (inp : ByteArray) (c : Int64) (x0 x5 x8 x9 x10 : UInt64) :
    view (blk5077 m inp c x0 x5 x8 x9 x10) = .err 0 3 := rfl

theorem v6160 (m : GuestMem) (inp : ByteArray) (c : Int64) (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 : UInt64) (d : ByteArray) :
    view (blk6160 m inp c x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 d) = .err x6 (if x6 = 0 then x7 else 0) := rfl

theorem v6159 (m : GuestMem) (inp : ByteArray) (c : Int64) (x0 x4 x5 x7 x8 x9 x10 : UInt64) :
    view (blk6159 m inp c x0 x4 x5 x7 x8 x9 x10) = .err 7 0 := rfl

macro "unblock" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp only [view_cond, view_ite, evalJcc64, Bool.cond_eq_ite, key, TOKEN, TOKEN22, Prod.mk.injEq, amount, pad, $ls,*])

theorem v5638 (m : GuestMem) (inp : ByteArray) (c : Int64) (x0 x4 x5 x7 x8 x9 x10 : UInt64) (d : ByteArray) :
    view (blk5638 m inp c x0 x4 x5 x7 x8 x9 x10 d)
      = if key d 48 = TOKEN ∧ key d 10552 = TOKEN then .ok 0 d else .err 6 0 := by
  unblock [blk5638, v6160, v3798]
  repeat' split
  all_goals simp_all

theorem v5183 (m : GuestMem) (inp : ByteArray) (c : Int64) (x0 x4 x5 x7 x8 x9 x10 : UInt64) (d : ByteArray) :
    view (blk5183 m inp c x0 x4 x5 x7 x8 x9 x10 d) = .ok 0 (moved inp d) := by
  unblock [blk5183, v3798, moved]
  repeat' split
  all_goals simp_all

theorem v5182 (m : GuestMem) (inp : ByteArray) (c : Int64) (x4 x5 x8 x9 x10 : UInt64) :
    view (blk5182 m inp c x4 x5 x8 x9 x10) = finish inp inp := by
  rw [blk5182, view_cond, v5638, v5183]
  unblock [finish]
  repeat' split
  all_goals simp_all

def signed (inp : ByteArray) (k : Res) : Res := if rd .b1 inp 21017 = 0 then .err 7 0 else k

def multisig (inp : ByteArray) (k : Res) : Res :=
  if rd .b1 inp 21106 ≠ 1 then (if rd .b1 inp 21106 ≠ 0 then .err 3 0 else .err 9 0)
  else if rd .b1 inp 21104 = 0 then k else .err 7 0

theorem v5180 (m : GuestMem) (inp : ByteArray) (c : Int64) (x4 x5 x8 x9 x10 : UInt64) :
    view (blk5180 m inp c x4 x5 x8 x9 x10) = signed inp (finish inp inp) := by
  rw [blk5180, view_cond, v6159, v5182]
  unblock [signed]
  repeat' split
  all_goals simp_all

theorem v6703 (m : GuestMem) (inp : ByteArray) (c : Int64) (x0 x5 x7 x8 x9 x10 : UInt64) :
    view (blk6703 m inp c x0 x5 x7 x8 x9 x10) = if rd .b1 inp 21106 ≠ 0 then .err 3 0 else .err 9 0 := by
  rw [blk6703, view_cond, v5078, v5471]
  unblock []
  repeat' split
  all_goals simp_all

theorem v6155 (m : GuestMem) (inp : ByteArray) (c : Int64) (x5 x8 x9 x10 : UInt64) :
    view (blk6155 m inp c x5 x8 x9 x10) = multisig inp (finish inp inp) := by
  rw [blk6155, view_cond, view_cond, v6703, v5182, v6159]
  unblock [multisig]
  repeat' split
  all_goals simp_all

theorem withAuthority_eq (inp : ByteArray) (k : Res) :
    withAuthority inp k = if isMultisig inp then multisig inp k else signed inp k := rfl

theorem v4784 (m : GuestMem) (inp : ByteArray) (c : Int64) (x0 x8 x9 x10 : UInt64) :
    view (blk4784 m inp c x0 x8 x9 x10) = ownerPath inp := by
  unblock [blk4784, v5078, v5180, v6155]
  repeat' split
  all_goals simp_all [ownerPath, withAuthority_eq, isMultisig, key, TOKEN, TOKEN22]

theorem v5637 (m : GuestMem) (inp : ByteArray) (c : Int64) (x9 x10 : UInt64) (d : ByteArray) :
    view (blk5637 m inp c x9 x10 d) = finish inp d := by
  rw [blk5637, view_cond, v5638, v5183]
  unblock [finish]
  repeat' split
  all_goals simp_all

theorem v5630 (m : GuestMem) (inp : ByteArray) (c : Int64) (x4 x5 x9 x10 : UInt64) :
    view (blk5630 m inp c x4 x5 x9 x10) = delegateSpend inp := by
  unblock [blk5630, v5078, v5637]
  repeat' split
  all_goals simp_all [-UInt64.not_lt, delegateSpend, delegateUsed, amount, pad]

theorem v5628 (m : GuestMem) (inp : ByteArray) (c : Int64) (x4 x5 x9 x10 : UInt64) :
    view (blk5628 m inp c x4 x5 x9 x10) = signed inp (delegateSpend inp) := by
  rw [blk5628, view_cond, v6159, v5630]
  unblock [signed]
  repeat' split
  all_goals simp_all

theorem v6698 (m : GuestMem) (inp : ByteArray) (c : Int64) (x5 x9 x10 : UInt64) :
    view (blk6698 m inp c x5 x9 x10) = multisig inp (delegateSpend inp) := by
  rw [blk6698, view_cond, view_cond, v6703, v5630, v6159]
  unblock [multisig]
  repeat' split
  all_goals simp_all

theorem v4333 (m : GuestMem) (inp : ByteArray) (c : Int64) (x9 x10 : UInt64) :
    view (blk4333 m inp c x9 x10) = delegatePath inp := by
  unblock [blk4333, v5628, v6698]
  repeat' split
  all_goals simp_all [delegatePath, withAuthority_eq, isMultisig, key, TOKEN, TOKEN22]

def authPath (inp : ByteArray) : Res :=
  if rd .b1 inp 168 = 1 ∧ key inp 172 = key inp 21024 then delegatePath inp else ownerPath inp

theorem v4319 (m : GuestMem) (inp : ByteArray) (c : Int64) (x8 x9 x10 : UInt64) :
    view (blk4319 m inp c x8 x9 x10) = authPath inp := by
  unblock [blk4319, v4784, v4333]
  repeat' split
  all_goals simp_all [authPath, key]

def mintPath (inp : ByteArray) : Res :=
  if key inp 96 ≠ key inp 10600 then .err 0 3 else authPath inp

theorem v4307 (m : GuestMem) (inp : ByteArray) (c : Int64) (x0 x8 x9 x10 : UInt64) :
    view (blk4307 m inp c x0 x8 x9 x10) = mintPath inp := by
  unblock [blk4307, v5077, v4319]
  repeat' split
  all_goals simp_all [mintPath, key]

theorem v4291 (m : GuestMem) (inp : ByteArray) (c : Int64) (x0 x5 x6 x7 x8 x9 x10 : UInt64) :
    view (blk4291 m inp c x0 x5 x6 x7 x8 x9 x10) = transferSpec inp := by
  unblock [blk4291, v5078, v5471, v4307]
  repeat' split
  all_goals simp_all [-UInt64.not_lt, transferSpec, mintPath, authPath, amount, pad]

theorem blk225_is_transfer (m : GuestMem) (inp : ByteArray) (c : Int64) (x0 x2 x3 x4 x5 x6 x7 x8 x9 x10 : UInt64) :
    view (blk225 m inp c x0 x2 x3 x4 x5 x6 x7 x8 x9 x10) = transferSpec inp := by
  rw [blk225, v4291]

theorem transfer_on_mainnet (sys : SyscallHandler) (m : GuestMem) (inp : ByteArray) (c : Int64)
    (x0 x2 x3 x4 x5 x6 x7 x8 x9 x10 : UInt64)
    (L : Layout m inp) (hc : (125 : Int) ≤ c.toInt) (G : Guard inp) :
    ∃ prog o, load elf = .ok prog ∧ prog.entryPc = 225 ∧
      Reaches prog sys (mkSt x0 0x400000000 x2 x3 x4 x5 x6 x7 x8 x9 x10 225 c #[] m) o ∧
      view o = transferSpec inp := by
  obtain ⟨p, hp, he, hr⟩ := entry_ok sys m inp c x0 x2 x3 x4 x5 x6 x7 x8 x9 x10 L hc G
  exact ⟨p, _, hp, he, hr, blk225_is_transfer m inp c x0 x2 x3 x4 x5 x6 x7 x8 x9 x10⟩

end Bytes.Transfer
