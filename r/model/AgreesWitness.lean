import Agrees
import ReturnedWitness

open LeanSVM LeanSVM.Verify
open LeanSVM.Verify.ConstructiveChainAuto (SplTransferFacts)
open Bytes.Callee (paysOut)
open Bytes.Witness (chainP kSrc kMint kDst)
open Bytes.Ran (TokenRan)

namespace Bytes.AgreesWitness
open Bytes.ReturnedWitness (mem inv presents)

theorem accepts : (defaultCpiHandler mem inv).1 = 0 := by native_decide

theorem pays_out_agrees_witness :
    Presents mem inv splTokenProgId (CallRecord.transferCheckedData 250 6) (paysOut kSrc kMint kDst) chainP ∧
    ∃ mem' : UInt64 → UInt8, defaultCpiHandler mem inv = (0, mem') ∧
      ∃ c1 : Chain,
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
  have run : defaultCpiHandler mem inv = (0, (defaultCpiHandler mem inv).2) := by
    first
      | exact Prod.ext accepts rfl
      | (have h : defaultCpiHandler mem inv =
            ((defaultCpiHandler mem inv).1, (defaultCpiHandler mem inv).2) := rfl
         rw [accepts] at h
         exact h)
  obtain ⟨c1, ran, lengths, returned⟩ := Bytes.Agrees.pays_out_agrees presents run (by decide) facts tag
  exact ⟨presents, _, run, c1, ran, lengths, returned,
    Bytes.CalleeHis.pays_out_answered presents (by decide) facts (.inl tag) ran lengths returned returned⟩

end Bytes.AgreesWitness

namespace Bytes.AgreesWitnessIn
open Bytes.CalleeFour (paysIn)
open Bytes.Witness (chain kPayer)
open Bytes.ReturnedWitnessIn (mem inv presents)

theorem accepts : (defaultCpiHandler mem inv).1 = 0 := by native_decide

theorem pays_in_agrees_witness :
    Presents mem inv splTokenProgId (CallRecord.transferCheckedData 250 6) (paysIn kSrc kMint kDst kPayer) chain ∧
    ∃ mem' : UInt64 → UInt8, defaultCpiHandler mem inv = (0, mem') ∧
      ∃ c1 : Chain,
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
  have run : defaultCpiHandler mem inv = (0, (defaultCpiHandler mem inv).2) := by
    first
      | exact Prod.ext accepts rfl
      | (have h : defaultCpiHandler mem inv =
            ((defaultCpiHandler mem inv).1, (defaultCpiHandler mem inv).2) := rfl
         rw [accepts] at h
         exact h)
  obtain ⟨c1, ran, lengths, returned⟩ :=
    Bytes.Agrees.pays_in_agrees presents run (by decide) (by decide) (by decide) (by decide) facts tag sizeA notMs
  exact ⟨presents, _, run, c1, ran, lengths, returned,
    Bytes.CalleeHis.pays_in_answered presents (by decide) (by decide) (by decide) (by decide) facts (.inl tag)
      sizeA notMs ran lengths returned returned⟩

end Bytes.AgreesWitnessIn
