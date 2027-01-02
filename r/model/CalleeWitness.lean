import Witness
import Callee
import CalleeFour

open LeanSvmJit.Sbpf Bytes Bytes.Token Bytes.Rule Bytes.Join Bytes.JoinFour Bytes.Witness
open Bytes.Callee (metasOf instrStart paysOut tcData pays_out_callee)
open Bytes.CalleeFour (paysIn pays_in_callee)
open Bytes.TransferCheckedSelf (viewS)
open LeanSVM.Verify.ConstructiveChainAuto (SplTransferFacts)
open LeanSVM (ACC_MEM_LO SvmState)
open LeanSVM.Verify (Pubkey splTokenProgId Chain commitIx Transferred AgaveTxBounds EndAccepted VerifyCpiHandler)

namespace Bytes.CalleeWitness

def quiet : VerifyCpiHandler := fun mem _ => (0, mem)

def inputOut : ByteArray :=
  region (instrStart chainP (metasOf (paysOut kSrc kMint kDst)) [kSrc] ixData splTokenProgId quiet []
    (fun _ _ => none)) (31488 + ixData.size)

def inputIn : ByteArray :=
  region (instrStart chain (metasOf (paysIn kSrc kMint kDst kPayer)) [kPayer] ixData splTokenProgId quiet []
    (fun _ _ => none)) (padOf (chain.acctOrEmpty kPayer).data.size + 41816 + ixData.size)

theorem flags_out (k : Pubkey) : k ∈ [kSrc] ↔ ∃ w, (k, w, true) ∈ paysOut kSrc kMint kDst := by
  constructor
  · intro hk
    have e : k = kSrc := List.mem_singleton.mp hk
    rw [e]
    exact ⟨false, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))⟩
  · intro h
    obtain ⟨w, hw⟩ := h
    have hw' : (k, w, true) ∈ [(kSrc, true, false), (kMint, false, false), (kDst, true, false),
        (kSrc, false, true)] := hw
    rcases List.mem_cons.mp hw' with e | hw'
    · have e2 : true = false := congrArg (fun t => t.2.2) e
      exact absurd e2 (by decide)
    rcases List.mem_cons.mp hw' with e | hw'
    · have e2 : true = false := congrArg (fun t => t.2.2) e
      exact absurd e2 (by decide)
    rcases List.mem_cons.mp hw' with e | hw'
    · have e2 : true = false := congrArg (fun t => t.2.2) e
      exact absurd e2 (by decide)
    rcases List.mem_cons.mp hw' with e | hw'
    · have ek : k = kSrc := congrArg (fun t => t.1) e
      rw [ek]
      exact List.mem_cons_self
    · cases hw'

theorem flags_in (k : Pubkey) : k ∈ [kPayer] ↔ ∃ w, (k, w, true) ∈ paysIn kSrc kMint kDst kPayer := by
  constructor
  · intro hk
    have e : k = kPayer := List.mem_singleton.mp hk
    rw [e]
    exact ⟨false, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))⟩
  · intro h
    obtain ⟨w, hw⟩ := h
    have hw' : (k, w, true) ∈ [(kSrc, true, false), (kMint, false, false), (kDst, true, false),
        (kPayer, false, true)] := hw
    rcases List.mem_cons.mp hw' with e | hw'
    · have e2 : true = false := congrArg (fun t => t.2.2) e
      exact absurd e2 (by decide)
    rcases List.mem_cons.mp hw' with e | hw'
    · have e2 : true = false := congrArg (fun t => t.2.2) e
      exact absurd e2 (by decide)
    rcases List.mem_cons.mp hw' with e | hw'
    · have e2 : true = false := congrArg (fun t => t.2.2) e
      exact absurd e2 (by decide)
    rcases List.mem_cons.mp hw' with e | hw'
    · have ek : k = kPayer := congrArg (fun t => t.1) e
      rw [ek]
      exact List.mem_cons_self
    · cases hw'

theorem pays_out_callee_witness (sys : SyscallHandler) :
    AgaveTxBounds chainP (metasOf (paysOut kSrc kMint kDst)) [kSrc] ixData ∧
    ∃ prog o d, load elf = .ok prog ∧
      Reaches prog sys (mkSt 0 0x400000000 0 0 0 0 0 0 0 0 0x200001000 225 200000 #[] (Check.mem0 inputOut)) o ∧
      viewS o = .ok 0 d ∧
      ∀ post : SvmState,
        (∀ i, i < 31488 + ixData.size → post.mem (ACC_MEM_LO + UInt64.ofNat i) = d.get! i) →
        post.cpiCalls = [] →
        EndAccepted chainP (metasOf (paysOut kSrc kMint kDst)) [kSrc] splTokenProgId post ∧
        Transferred chainP (commitIx chainP (metasOf (paysOut kSrc kMint kDst)) [kSrc] post) kMint kSrc kDst kSrc
          250 := by
  have facts : SplTransferFacts (chainP.acctOrEmpty kSrc) (chainP.acctOrEmpty kMint) (chainP.acctOrEmpty kDst)
      kMint kSrc 250 6 :=
    ⟨by native_decide, by native_decide, by native_decide, by native_decide, by native_decide, by native_decide,
      by native_decide, by native_decide, by native_decide, by native_decide, by native_decide, by native_decide,
      by native_decide, by native_decide, by native_decide, by native_decide, by native_decide, by native_decide,
      by native_decide, by native_decide⟩
  obtain ⟨hB, p, o, d, hp, _, hr, hv, h⟩ :=
    pays_out_callee sys (Check.mem0 inputOut) 200000 (Check.mem0 inputOut).stack.data 4096 0 0 0 0 0 0 0 0 0
      0x200001000 chainP kSrc kMint kDst 250 6 (by decide) facts (.inl (by native_decide)) quiet []
      (fun _ _ => none) [kSrc] ixData (by native_decide) flags_out
      (layout0 inputOut) (frame0 inputOut) (by native_decide)
  exact ⟨hB, p, o, d, hp, hr, hv, h⟩

theorem pays_in_callee_witness (sys : SyscallHandler) :
    AgaveTxBounds chain (metasOf (paysIn kSrc kMint kDst kPayer)) [kPayer] ixData ∧
    ∃ prog o d, load elf = .ok prog ∧
      Reaches prog sys (mkSt 0 0x400000000 0 0 0 0 0 0 0 0 0x200001000 225 200000 #[] (Check.mem0 inputIn)) o ∧
      view o = .ok 0 d ∧
      ∀ post : SvmState,
        (∀ i, i < padOf (chain.acctOrEmpty kPayer).data.size + 41816 + ixData.size →
          post.mem (ACC_MEM_LO + UInt64.ofNat i) = d.get! i) →
        post.cpiCalls = [] →
        EndAccepted chain (metasOf (paysIn kSrc kMint kDst kPayer)) [kPayer] splTokenProgId post ∧
        Transferred chain (commitIx chain (metasOf (paysIn kSrc kMint kDst kPayer)) [kPayer] post) kMint kSrc kDst
          kPayer 250 := by
  have facts : SplTransferFacts (chain.acctOrEmpty kSrc) (chain.acctOrEmpty kMint) (chain.acctOrEmpty kDst)
      kMint kPayer 250 6 :=
    ⟨by native_decide, by native_decide, by native_decide, by native_decide, by native_decide, by native_decide,
      by native_decide, by native_decide, by native_decide, by native_decide, by native_decide, by native_decide,
      by native_decide, by native_decide, by native_decide, by native_decide, by native_decide, by native_decide,
      by native_decide, by native_decide⟩
  obtain ⟨hB, p, o, d, hp, _, hr, hv, h⟩ :=
    pays_in_callee sys (Check.mem0 inputIn) 200000 (Check.mem0 inputIn).stack.data 4096 0 0 0 0 0 0 0 0 0
      0x200001000 chain kSrc kMint kDst kPayer 250 6 (by decide) (by decide) (by decide) (by decide)
      facts (.inl (by native_decide)) (by native_decide) (fun h => absurd h (by native_decide))
      quiet [] (fun _ _ => none) [kPayer] ixData (by native_decide) flags_in
      (layout0 inputIn) (frame0 inputIn) (by native_decide)
  exact ⟨hB, p, o, d, hp, hr, hv, h⟩

end Bytes.CalleeWitness
