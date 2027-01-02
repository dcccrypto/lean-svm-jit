import Agrees
import ReturnedWitness

open LeanSVM LeanSVM.Verify
open LeanSVM.Verify.ConstructiveChainAuto (SplTransferFacts)
open Bytes.Callee (paysOut)
open Bytes.Witness (chainP kSrc kMint kDst)
open Bytes.Ran (TokenRan)

namespace Bytes.AgreesWitness
open Bytes.ReturnedWitness (mem inv presents info)

theorem facts : SplTransferFacts (chainP.acctOrEmpty kSrc) (chainP.acctOrEmpty kMint) (chainP.acctOrEmpty kDst)
    kMint kSrc 250 6 :=
  ⟨by native_decide, by native_decide, by native_decide, by native_decide, by native_decide, by native_decide,
    by native_decide, by native_decide, by native_decide, by native_decide, by native_decide, by native_decide,
    by native_decide, by native_decide, by native_decide, by native_decide, by native_decide, by native_decide,
    by native_decide, by native_decide⟩

theorem tag : (chainP.acctOrEmpty kSrc).splDelegateOpt = 0 := by native_decide

theorem once : ∀ s a : CpiAccountInfo, inv.infos[0]? = some s → inv.infos[3]? = some a →
    s.lamportsPtr = a.lamportsPtr ∨
      cpiSignedBySeeds mem inv.callerProgramId a.keyPtr inv.seedsPtr inv.seedsLen = true := by
  intro s a first fourth
  have h0 : inv.infos[0]? = some (info 0 0 165 false true) := rfl
  have h3 : inv.infos[3]? = some (info 3 0 165 true false) := rfl
  obtain rfl : info 0 0 165 false true = s := Option.some.inj (h0.symm.trans first)
  obtain rfl : info 3 0 165 true false = a := Option.some.inj (h3.symm.trans fourth)
  exact .inl rfl

theorem pays_out_joins_witness :
    Presents mem inv splTokenProgId (CallRecord.transferCheckedData 250 6) (paysOut kSrc kMint kDst) chainP ∧
    ∃ (mem' : UInt64 → UInt8) (c1 : Chain), defaultCpiHandler mem inv = (0, mem') ∧
      TokenRan 218 (CallRecord.transferCheckedData 250 6) (paysOut kSrc kMint kDst) chainP c1 ∧
      (∀ (i : Nat) (x : CpiAccountInfo), inv.infos[i]? = some x →
        memReadU64 mem' (x.lamportsPtr + 8) = x.dataLen) ∧
      Answered mem' inv splTokenProgId (paysOut kSrc kMint kDst) chainP c1 ∧
      Transferred chainP c1 kMint kSrc kDst kSrc 250 := by
  obtain ⟨mem', c1, run, ran, lengths, returned⟩ :=
    Bytes.Agrees.pays_out_joins (defaultCpiHandler_satisfies_cpiPolicyNested ReturnedWitness.caller) presents
      (by decide) facts tag once
  exact ⟨presents, mem', c1, run, ran, lengths, returned,
    Bytes.CalleeHis.pays_out_answered presents (by decide) facts (.inl tag) ran lengths returned returned⟩

theorem pays_out_is_call_witness :
    ∃ c1 : Chain,
      TokenRan 218 (CallRecord.transferCheckedData 250 6) (paysOut kSrc kMint kDst) chainP c1 ∧
      AfterCall defaultCpiHandler splTokenProgId (CallRecord.transferCheckedData 250 6) (paysOut kSrc kMint kDst)
        chainP c1 :=
  Bytes.Agrees.pays_out_is_call (defaultCpiHandler_satisfies_cpiPolicyNested ReturnedWitness.caller) presents
    (by decide) facts tag once

end Bytes.AgreesWitness

namespace Bytes.AgreesWitnessIn
open Bytes.CalleeFour (paysIn)
open Bytes.Witness (chain kPayer)
open Bytes.ReturnedWitnessIn (mem inv presents)

theorem facts : SplTransferFacts (chain.acctOrEmpty kSrc) (chain.acctOrEmpty kMint) (chain.acctOrEmpty kDst)
    kMint kPayer 250 6 :=
  ⟨by native_decide, by native_decide, by native_decide, by native_decide, by native_decide, by native_decide,
    by native_decide, by native_decide, by native_decide, by native_decide, by native_decide, by native_decide,
    by native_decide, by native_decide, by native_decide, by native_decide, by native_decide, by native_decide,
    by native_decide, by native_decide⟩

theorem tag : (chain.acctOrEmpty kSrc).splDelegateOpt = 0 := by native_decide

theorem sizeA : (chain.acctOrEmpty kPayer).data.size ≤ 10485760 := by native_decide

theorem notMs : (chain.acctOrEmpty kPayer).data.size = 355 →
    (chain.acctOrEmpty kPayer).owner ≠ splTokenProgId ∧ (chain.acctOrEmpty kPayer).owner ≠ splToken2022ProgId :=
  fun h => absurd h (by native_decide)

theorem pays_in_joins_witness :
    Presents mem inv splTokenProgId (CallRecord.transferCheckedData 250 6) (paysIn kSrc kMint kDst kPayer) chain ∧
    ∃ (mem' : UInt64 → UInt8) (c1 : Chain), defaultCpiHandler mem inv = (0, mem') ∧
      TokenRan 153 (CallRecord.transferCheckedData 250 6) (paysIn kSrc kMint kDst kPayer) chain c1 ∧
      (∀ (i : Nat) (x : CpiAccountInfo), inv.infos[i]? = some x →
        memReadU64 mem' (x.lamportsPtr + 8) = x.dataLen) ∧
      Answered mem' inv splTokenProgId (paysIn kSrc kMint kDst kPayer) chain c1 ∧
      Transferred chain c1 kMint kSrc kDst kPayer 250 := by
  obtain ⟨mem', c1, run, ran, lengths, returned⟩ :=
    Bytes.Agrees.pays_in_joins (defaultCpiHandler_satisfies_cpiPolicyNested ReturnedWitnessIn.caller) presents
      (by decide) (by decide) (by decide) (by decide) facts tag sizeA notMs
  exact ⟨presents, mem', c1, run, ran, lengths, returned,
    Bytes.CalleeHis.pays_in_answered presents (by decide) (by decide) (by decide) (by decide) facts (.inl tag)
      sizeA notMs ran lengths returned returned⟩

theorem pays_in_is_call_witness :
    ∃ c1 : Chain,
      TokenRan 153 (CallRecord.transferCheckedData 250 6) (paysIn kSrc kMint kDst kPayer) chain c1 ∧
      AfterCall defaultCpiHandler splTokenProgId (CallRecord.transferCheckedData 250 6)
        (paysIn kSrc kMint kDst kPayer) chain c1 :=
  Bytes.Agrees.pays_in_is_call (defaultCpiHandler_satisfies_cpiPolicyNested ReturnedWitnessIn.caller) presents
    (by decide) (by decide) (by decide) (by decide) facts tag sizeA notMs

end Bytes.AgreesWitnessIn
