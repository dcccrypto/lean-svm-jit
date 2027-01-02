import Callee
import CalleeFour
import LeanSVM.Svm.ElfStep
import LeanSVM.Verify.TransactionHandlerTransfer

open LeanSvmJit.Sbpf Bytes Bytes.Token Bytes.Join Bytes.JoinFour Bytes.Callee Bytes.CalleeFour
open Bytes.TransferCheckedSelf (viewS)
open LeanSVM (ACC_MEM_LO SvmState CpiInvocation)
open LeanSVM.Verify (Pubkey splTokenProgId splToken2022ProgId Chain TxAccMeta VerifyCpiHandler commitIx Transferred AgaveTxBounds
  EndAccepted)
open LeanSVM.Verify.ConstructiveChainAuto (SplTransferFacts)

namespace Bytes.CalleeHis

theorem metasOf_is_his (accounts : List (Pubkey × Bool × Bool)) :
    Bytes.Callee.metasOf accounts = LeanSVM.Verify.metasOf accounts := rfl

theorem instrStart_is_his (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (data : ByteArray)
    (progId : Pubkey) (cpi : VerifyCpiHandler) (linked : List (List UInt8))
    (returns : (UInt64 → UInt8) → CpiInvocation → Option (List UInt8 × List UInt8)) :
    Bytes.Callee.instrStart c metas signers data progId cpi linked returns =
      LeanSVM.Svm.instrStart c metas signers data progId cpi linked returns := rfl

theorem tcData_is_his (amt : UInt64) (dec : UInt8) :
    tcData amt dec = LeanSVM.Verify.CallRecord.transferCheckedData amt dec := rfl

theorem pays_out_callee_his (sys : SyscallHandler) (m : GuestMem) (cu : Int64) (stk : ByteArray) (fp : Nat)
    (x0 x2 x3 x4 x5 x6 x7 x8 x9 x10 : UInt64)
    (c : Chain) (vault mint dest : Pubkey) (amt : UInt64) (dec : UInt8)
    (hVD : vault ≠ dest)
    (facts : SplTransferFacts (c.acctOrEmpty vault) (c.acctOrEmpty mint) (c.acctOrEmpty dest) mint vault amt dec)
    (tag01 : (c.acctOrEmpty vault).splDelegateOpt = 0 ∨ (c.acctOrEmpty vault).splDelegateOpt = 1)
    (inner : VerifyCpiHandler) (linked : List (List UInt8))
    (returns : (UInt64 → UInt8) → CpiInvocation → Option (List UInt8 × List UInt8))
    (signers : List Pubkey) (ix : ByteArray)
    (hdata : ix.data.toList = LeanSVM.Verify.CallRecord.transferCheckedData amt dec)
    (hsigners : ∀ k, k ∈ signers ↔ ∃ w, (k, w, true) ∈ paysOut vault mint dest)
    (L : Layout m (region (LeanSVM.Svm.instrStart c (LeanSVM.Verify.metasOf (paysOut vault mint dest)) signers ix
      splTokenProgId inner linked returns) (31488 + ix.size)))
    (F : Frame m stk x10 fp) (hc : (218 : Int) ≤ cu.toInt) :
    AgaveTxBounds c (LeanSVM.Verify.metasOf (paysOut vault mint dest)) signers ix ∧
    ∃ prog o d, load elf = .ok prog ∧ prog.entryPc = 225 ∧
      Reaches prog sys (mkSt x0 0x400000000 x2 x3 x4 x5 x6 x7 x8 x9 x10 225 cu #[] m) o ∧
      viewS o = .ok 0 d ∧
      ∀ post : SvmState,
        (∀ i, i < 31488 + ix.size → post.mem (ACC_MEM_LO + UInt64.ofNat i) = d.get! i) →
        post.cpiCalls = [] →
        EndAccepted c (LeanSVM.Verify.metasOf (paysOut vault mint dest)) signers splTokenProgId post ∧
        Transferred c (commitIx c (LeanSVM.Verify.metasOf (paysOut vault mint dest)) signers post) mint vault dest
          vault amt :=
  pays_out_callee sys m cu stk fp x0 x2 x3 x4 x5 x6 x7 x8 x9 x10 c vault mint dest amt dec hVD facts tag01 inner
    linked returns signers ix hdata hsigners L F hc

theorem pays_in_callee_his (sys : SyscallHandler) (m : GuestMem) (cu : Int64) (stk : ByteArray) (fp : Nat)
    (x0 x2 x3 x4 x5 x6 x7 x8 x9 x10 : UInt64)
    (c : Chain) (source mint vault authority : Pubkey) (amt : UInt64) (dec : UInt8)
    (hSV : source ≠ vault) (hSA : source ≠ authority) (hMA : mint ≠ authority) (hVA : vault ≠ authority)
    (facts : SplTransferFacts (c.acctOrEmpty source) (c.acctOrEmpty mint) (c.acctOrEmpty vault) mint authority
      amt dec)
    (tag01 : (c.acctOrEmpty source).splDelegateOpt = 0 ∨ (c.acctOrEmpty source).splDelegateOpt = 1)
    (sizeA : (c.acctOrEmpty authority).data.size ≤ 10485760)
    (notMs : (c.acctOrEmpty authority).data.size = 355 →
      (c.acctOrEmpty authority).owner ≠ splTokenProgId ∧ (c.acctOrEmpty authority).owner ≠ splToken2022ProgId)
    (inner : VerifyCpiHandler) (linked : List (List UInt8))
    (returns : (UInt64 → UInt8) → CpiInvocation → Option (List UInt8 × List UInt8))
    (signers : List Pubkey) (ix : ByteArray)
    (hdata : ix.data.toList = LeanSVM.Verify.CallRecord.transferCheckedData amt dec)
    (hsigners : ∀ k, k ∈ signers ↔ ∃ w, (k, w, true) ∈ paysIn source mint vault authority)
    (L : Layout m (region (LeanSVM.Svm.instrStart c (LeanSVM.Verify.metasOf (paysIn source mint vault authority))
      signers ix splTokenProgId inner linked returns) (padOf (c.acctOrEmpty authority).data.size + 41816 + ix.size)))
    (F : Frame m stk x10 fp) (hc : (153 : Int) ≤ cu.toInt) :
    AgaveTxBounds c (LeanSVM.Verify.metasOf (paysIn source mint vault authority)) signers ix ∧
    ∃ prog o d, load elf = .ok prog ∧ prog.entryPc = 225 ∧
      Reaches prog sys (mkSt x0 0x400000000 x2 x3 x4 x5 x6 x7 x8 x9 x10 225 cu #[] m) o ∧
      view o = .ok 0 d ∧
      ∀ post : SvmState,
        (∀ i, i < padOf (c.acctOrEmpty authority).data.size + 41816 + ix.size →
          post.mem (ACC_MEM_LO + UInt64.ofNat i) = d.get! i) →
        post.cpiCalls = [] →
        EndAccepted c (LeanSVM.Verify.metasOf (paysIn source mint vault authority)) signers splTokenProgId post ∧
        Transferred c (commitIx c (LeanSVM.Verify.metasOf (paysIn source mint vault authority)) signers post) mint
          source vault authority amt :=
  pays_in_callee sys m cu stk fp x0 x2 x3 x4 x5 x6 x7 x8 x9 x10 c source mint vault authority amt dec hSV hSA hMA
    hVA facts tag01 sizeA notMs inner linked returns signers ix hdata hsigners L F hc

end Bytes.CalleeHis
