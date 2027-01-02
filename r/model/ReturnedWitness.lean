import Returned
import CalleeWitness
import LeanSVM.Verify.CalleeDeployed

open LeanSVM LeanSVM.Verify
open LeanSVM.Verify.ConstructiveChainAuto (SplTransferFacts)
open Bytes.Callee (paysOut)
open Bytes.Witness (chainP kSrc kMint kDst)
open Bytes.Ran (TokenRan)

namespace Bytes.ReturnedWitness

def caller : Pubkey := ⟨8, 8, 8, 8⟩

def callerMetas : List TxAccMeta :=
  LeanSVM.Verify.metasOf [(kSrc, true, true), (kMint, false, false), (kDst, true, false)]

def specs : List SerializedAccSpec := txAccSpecs chainP callerMetas [kSrc]

def input : SvmState := serializeTx chainP callerMetas [kSrc] ByteArray.empty caller
def stack : UInt64 := 0x200000000
def slot (i : Nat) : Ptr := accPtr ACC_MEM_LO specs i

def info (n i : Nat) (len : UInt64) (signs writes : Bool) : CpiAccountInfo :=
  { infoPtr := stack + 256 + UInt64.ofNat (56 * n), keyPtr := slot i + 8, lamportsPtr := slot i + 72,
    dataLen := len, dataPtr := slot i + 88, ownerPtr := slot i + 40, isSigner := signs, isWritable := writes }

def infos : List CpiAccountInfo :=
  [info 0 0 165 false true, info 1 1 82 false false, info 2 2 165 false true, info 3 0 165 true false]

def mem : UInt64 → UInt8 :=
  let m := memWritePubkey input.mem stack splTokenProgId
  let m := memWriteU64 m (stack + 32) 0xFA0C
  let m := memWriteU64 m (stack + 40) 0x0600
  let m := memWriteU64 m (stack + 64) (slot 0 + 8)
  let m := memWriteU64 m (stack + 72) 0x0001
  let m := memWriteU64 m (stack + 80) (slot 1 + 8)
  let m := memWriteU64 m (stack + 88) 0
  let m := memWriteU64 m (stack + 96) (slot 2 + 8)
  let m := memWriteU64 m (stack + 104) 0x0001
  let m := memWriteU64 m (stack + 112) (slot 0 + 8)
  let m := memWriteU64 m (stack + 120) 0x0100
  let m := memWriteU64 m (stack + 256 + 16) 165
  let m := memWriteU64 m (stack + 312 + 16) 82
  let m := memWriteU64 m (stack + 368 + 16) 165
  memWriteU64 m (stack + 424 + 16) 165

def inv : CpiInvocation :=
  { progKeyPtr := stack, metasPtr := stack + 64, metasLen := 4, dataPtr := stack + 32, dataLen := 10,
    infos, seedsPtr := 0, seedsLen := 0, callerProgramId := pubkeyToBytes caller,
    callerSlotPrivileges := input.callerSlotPrivileges, rent := chainP.rent, slot := chainP.slot,
    unixTimestamp := chainP.unixTimestamp, epoch := chainP.epoch,
    epochStartTimestamp := chainP.epochStartTimestamp, leaderScheduleEpoch := chainP.leaderScheduleEpoch }

theorem presents :
    Presents mem inv splTokenProgId (CallRecord.transferCheckedData 250 6) (paysOut kSrc kMint kDst) chainP := by
  constructor
  case program => native_decide
  case sysvars => rfl
  case data => native_decide
  case metas => native_decide
  case infos =>
    have same : ∀ x y : CpiAccountSnapshot, x.key = y.key → x.lamports = y.lamports → x.owner = y.owner →
        x.data = y.data → x = y := fun x y k l o d => by
      cases x
      cases y
      simp only [CpiAccountSnapshot.mk.injEq]
      exact ⟨k, l, o, d⟩
    have e0 : cpiSnapshot mem (info 0 0 165 false true) = CpiAccountSnapshot.of (chainP.acctOrEmpty kSrc) :=
      same _ _ (by native_decide) (by native_decide) (by native_decide) (by native_decide)
    have e1 : cpiSnapshot mem (info 1 1 82 false false) = CpiAccountSnapshot.of (chainP.acctOrEmpty kMint) :=
      same _ _ (by native_decide) (by native_decide) (by native_decide) (by native_decide)
    have e2 : cpiSnapshot mem (info 2 2 165 false true) = CpiAccountSnapshot.of (chainP.acctOrEmpty kDst) :=
      same _ _ (by native_decide) (by native_decide) (by native_decide) (by native_decide)
    have e3 : cpiSnapshot mem (info 3 0 165 true false) = CpiAccountSnapshot.of (chainP.acctOrEmpty kSrc) :=
      same _ _ (by native_decide) (by native_decide) (by native_decide) (by native_decide)
    have list : [cpiSnapshot mem (info 0 0 165 false true), cpiSnapshot mem (info 1 1 82 false false),
        cpiSnapshot mem (info 2 2 165 false true), cpiSnapshot mem (info 3 0 165 true false)] =
        [CpiAccountSnapshot.of (chainP.acctOrEmpty kSrc), CpiAccountSnapshot.of (chainP.acctOrEmpty kMint),
          CpiAccountSnapshot.of (chainP.acctOrEmpty kDst), CpiAccountSnapshot.of (chainP.acctOrEmpty kSrc)] := by
      rw [e0, e1, e2, e3]
    exact list
  case pinned => native_decide
  case lengths => native_decide
  case stored => native_decide
  case privileges =>
    intro i a x h h'
    match i, h, h' with
    | 0, h, h' | 1, h, h' | 2, h, h' | 3, h, h' =>
      obtain rfl := Option.some.inj h
      obtain rfl := Option.some.inj h'
      native_decide
  case slots =>
    intro x member
    simp only [inv, infos, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl
    all_goals exact ⟨by native_decide, by native_decide, by native_decide, by native_decide, by native_decide,
      by native_decide⟩
  case executable =>
    intro i a x h h' plain
    match i, h, h' with
    | 0, _, h' | 1, _, h' | 2, _, h' | 3, _, h' =>
      obtain rfl := Option.some.inj h'
      native_decide
  case apart => native_decide
  case recorded =>
    have all : inv.infos.all (fun info => (cpiSlotAt inv.callerSlots info.lamportsPtr).all fun cs =>
        decide (info.dataLen.toNat ≤ cs.info.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat)) = true := by
      native_decide
    intro info listed cs found
    have one := List.all_eq_true.mp all info listed
    rw [found] at one
    exact of_decide_eq_true one
  case written => exact fun _ _ _ _ _ _ => cpiNoProgramRecord_nil _ _
  case records => exact fun _ _ _ among => nomatch among

theorem pays_out_answered_witness :
    Presents mem inv splTokenProgId (CallRecord.transferCheckedData 250 6) (paysOut kSrc kMint kDst) chainP ∧
    ∃ (c1 : Chain) (mem' : UInt64 → UInt8),
      TokenRan 218 (CallRecord.transferCheckedData 250 6) (paysOut kSrc kMint kDst) chainP c1 ∧
      (∀ (i : Nat) (x : CpiAccountInfo), inv.infos[i]? = some x →
        memReadU64 mem' (x.lamportsPtr + 8) = x.dataLen) ∧
      Answered mem' inv splTokenProgId (paysOut kSrc kMint kDst) chainP c1 ∧
      Transferred chainP c1 kMint kSrc kDst kSrc 250 := by
  have facts : SplTransferFacts (chainP.acctOrEmpty kSrc) (chainP.acctOrEmpty kMint) (chainP.acctOrEmpty kDst)
      kMint kSrc 250 6 :=
    ⟨by native_decide, by native_decide, by native_decide, by native_decide, by native_decide, by native_decide,
      by native_decide, by native_decide, by native_decide, by native_decide, by native_decide, by native_decide,
      by native_decide, by native_decide, by native_decide, by native_decide, by native_decide, by native_decide,
      by native_decide, by native_decide⟩
  have tag : (chainP.acctOrEmpty kSrc).splDelegateOpt = 0 := by native_decide
  obtain ⟨c1, mem', ran, lengths, returned⟩ :=
    Bytes.Returned.pays_out_returned presents (by decide) facts (.inl tag)
  exact ⟨presents, c1, mem', ran, lengths, returned,
    Bytes.CalleeHis.pays_out_answered presents (by decide) facts (.inl tag) ran lengths returned returned⟩

end Bytes.ReturnedWitness

namespace Bytes.ReturnedWitnessIn
open Bytes.CalleeFour (paysIn)
open Bytes.Witness (chain kPayer)

def caller : Pubkey := ⟨8, 8, 8, 8⟩

def callerMetas : List TxAccMeta :=
  LeanSVM.Verify.metasOf [(kSrc, true, false), (kMint, false, false), (kDst, true, false), (kPayer, false, true)]

def specs : List SerializedAccSpec := txAccSpecs chain callerMetas [kPayer]

def input : SvmState := serializeTx chain callerMetas [kPayer] ByteArray.empty caller
def stack : UInt64 := 0x200000000
def slot (i : Nat) : Ptr := accPtr ACC_MEM_LO specs i

def info (n i : Nat) (len : UInt64) (signs writes : Bool) : CpiAccountInfo :=
  { infoPtr := stack + 256 + UInt64.ofNat (56 * n), keyPtr := slot i + 8, lamportsPtr := slot i + 72,
    dataLen := len, dataPtr := slot i + 88, ownerPtr := slot i + 40, isSigner := signs, isWritable := writes }

def infos : List CpiAccountInfo :=
  [info 0 0 165 false true, info 1 1 82 false false, info 2 2 165 false true, info 3 3 0 true false]

def mem : UInt64 → UInt8 :=
  let m := memWritePubkey input.mem stack splTokenProgId
  let m := memWriteU64 m (stack + 32) 0xFA0C
  let m := memWriteU64 m (stack + 40) 0x0600
  let m := memWriteU64 m (stack + 64) (slot 0 + 8)
  let m := memWriteU64 m (stack + 72) 0x0001
  let m := memWriteU64 m (stack + 80) (slot 1 + 8)
  let m := memWriteU64 m (stack + 88) 0
  let m := memWriteU64 m (stack + 96) (slot 2 + 8)
  let m := memWriteU64 m (stack + 104) 0x0001
  let m := memWriteU64 m (stack + 112) (slot 3 + 8)
  let m := memWriteU64 m (stack + 120) 0x0100
  let m := memWriteU64 m (stack + 256 + 16) 165
  let m := memWriteU64 m (stack + 312 + 16) 82
  let m := memWriteU64 m (stack + 368 + 16) 165
  memWriteU64 m (stack + 424 + 16) 0

def inv : CpiInvocation :=
  { progKeyPtr := stack, metasPtr := stack + 64, metasLen := 4, dataPtr := stack + 32, dataLen := 10,
    infos, seedsPtr := 0, seedsLen := 0, callerProgramId := pubkeyToBytes caller,
    callerSlotPrivileges := input.callerSlotPrivileges, rent := chain.rent, slot := chain.slot,
    unixTimestamp := chain.unixTimestamp, epoch := chain.epoch,
    epochStartTimestamp := chain.epochStartTimestamp, leaderScheduleEpoch := chain.leaderScheduleEpoch }

theorem presents :
    Presents mem inv splTokenProgId (CallRecord.transferCheckedData 250 6) (paysIn kSrc kMint kDst kPayer)
      chain := by
  constructor
  case program => native_decide
  case sysvars => rfl
  case data => native_decide
  case metas => native_decide
  case infos =>
    have same : ∀ x y : CpiAccountSnapshot, x.key = y.key → x.lamports = y.lamports → x.owner = y.owner →
        x.data = y.data → x = y := fun x y k l o d => by
      cases x
      cases y
      simp only [CpiAccountSnapshot.mk.injEq]
      exact ⟨k, l, o, d⟩
    have e0 : cpiSnapshot mem (info 0 0 165 false true) = CpiAccountSnapshot.of (chain.acctOrEmpty kSrc) :=
      same _ _ (by native_decide) (by native_decide) (by native_decide) (by native_decide)
    have e1 : cpiSnapshot mem (info 1 1 82 false false) = CpiAccountSnapshot.of (chain.acctOrEmpty kMint) :=
      same _ _ (by native_decide) (by native_decide) (by native_decide) (by native_decide)
    have e2 : cpiSnapshot mem (info 2 2 165 false true) = CpiAccountSnapshot.of (chain.acctOrEmpty kDst) :=
      same _ _ (by native_decide) (by native_decide) (by native_decide) (by native_decide)
    have e3 : cpiSnapshot mem (info 3 3 0 true false) = CpiAccountSnapshot.of (chain.acctOrEmpty kPayer) :=
      same _ _ (by native_decide) (by native_decide) (by native_decide) (by native_decide)
    have list : [cpiSnapshot mem (info 0 0 165 false true), cpiSnapshot mem (info 1 1 82 false false),
        cpiSnapshot mem (info 2 2 165 false true), cpiSnapshot mem (info 3 3 0 true false)] =
        [CpiAccountSnapshot.of (chain.acctOrEmpty kSrc), CpiAccountSnapshot.of (chain.acctOrEmpty kMint),
          CpiAccountSnapshot.of (chain.acctOrEmpty kDst), CpiAccountSnapshot.of (chain.acctOrEmpty kPayer)] := by
      rw [e0, e1, e2, e3]
    exact list
  case pinned => native_decide
  case lengths => native_decide
  case stored => native_decide
  case privileges =>
    intro i a x h h'
    match i, h, h' with
    | 0, h, h' | 1, h, h' | 2, h, h' | 3, h, h' =>
      obtain rfl := Option.some.inj h
      obtain rfl := Option.some.inj h'
      native_decide
  case slots =>
    intro x member
    simp only [inv, infos, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl
    all_goals exact ⟨by native_decide, by native_decide, by native_decide, by native_decide, by native_decide,
      by native_decide⟩
  case executable =>
    intro i a x h h' plain
    match i, h, h' with
    | 0, _, h' | 1, _, h' | 2, _, h' | 3, _, h' =>
      obtain rfl := Option.some.inj h'
      native_decide
  case apart => native_decide
  case recorded =>
    have all : inv.infos.all (fun info => (cpiSlotAt inv.callerSlots info.lamportsPtr).all fun cs =>
        decide (info.dataLen.toNat ≤ cs.info.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat)) = true := by
      native_decide
    intro info listed cs found
    have one := List.all_eq_true.mp all info listed
    rw [found] at one
    exact of_decide_eq_true one
  case written => exact fun _ _ _ _ _ _ => cpiNoProgramRecord_nil _ _
  case records => exact fun _ _ _ among => nomatch among

theorem pays_in_answered_witness :
    Presents mem inv splTokenProgId (CallRecord.transferCheckedData 250 6) (paysIn kSrc kMint kDst kPayer)
      chain ∧
    ∃ (c1 : Chain) (mem' : UInt64 → UInt8),
      TokenRan 153 (CallRecord.transferCheckedData 250 6) (paysIn kSrc kMint kDst kPayer) chain c1 ∧
      (∀ (i : Nat) (x : CpiAccountInfo), inv.infos[i]? = some x →
        memReadU64 mem' (x.lamportsPtr + 8) = x.dataLen) ∧
      Answered mem' inv splTokenProgId (paysIn kSrc kMint kDst kPayer) chain c1 ∧
      Transferred chain c1 kMint kSrc kDst kPayer 250 := by
  have facts : SplTransferFacts (chain.acctOrEmpty kSrc) (chain.acctOrEmpty kMint) (chain.acctOrEmpty kDst)
      kMint kPayer 250 6 :=
    ⟨by native_decide, by native_decide, by native_decide, by native_decide, by native_decide, by native_decide,
      by native_decide, by native_decide, by native_decide, by native_decide, by native_decide, by native_decide,
      by native_decide, by native_decide, by native_decide, by native_decide, by native_decide, by native_decide,
      by native_decide, by native_decide⟩
  have tag : (chain.acctOrEmpty kSrc).splDelegateOpt = 0 := by native_decide
  have sizeA : (chain.acctOrEmpty kPayer).data.size ≤ 10485760 := by native_decide
  have notMs : (chain.acctOrEmpty kPayer).data.size = 355 →
      (chain.acctOrEmpty kPayer).owner ≠ splTokenProgId ∧ (chain.acctOrEmpty kPayer).owner ≠ splToken2022ProgId :=
    fun h => absurd h (by native_decide)
  obtain ⟨c1, mem', ran, lengths, returned⟩ :=
    Bytes.Returned.pays_in_returned presents (by decide) (by decide) (by decide) (by decide) facts (.inl tag)
      sizeA notMs
  exact ⟨presents, c1, mem', ran, lengths, returned,
    Bytes.CalleeHis.pays_in_answered presents (by decide) (by decide) (by decide) (by decide) facts (.inl tag)
      sizeA notMs ran lengths returned returned⟩

end Bytes.ReturnedWitnessIn
