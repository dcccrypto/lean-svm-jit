import Field
import Works
import WorksFour
import Bytes.Check

open LeanSvmJit.Sbpf Bytes Bytes.Token Bytes.TransferChecked Bytes.Rule Bytes.Join Bytes.JoinFour Bytes.Field
open Bytes.Works (Paid pay_out_works)
open Bytes.WorksFour (PaidBy four_accounts_works)
open LeanSVM.Verify.ConstructiveChainAuto (SplTransferFacts)
open LeanSVM (ACC_MEM_LO SvmState rentExemptMinBalance)
open LeanSVM.Verify (ChainAcct Pubkey byteArrayRead splTokenProgId TokenProgramRule Chain serializeTx commitIx
  CompiledIx SolanaMessage toTxAccMetas msgSigners SanitizedTx Ed25519Verifier Ed25519CryptoAssumptions
  ExternalSignersValid ChainDataBounded)

namespace Bytes.Witness

abbrev kSrc : Pubkey := ⟨11, 0, 0, 0⟩
abbrev kMint : Pubkey := ⟨12, 0, 0, 0⟩
abbrev kDst : Pubkey := ⟨13, 0, 0, 0⟩
abbrev kPayer : Pubkey := ⟨14, 0, 0, 0⟩

def bytesOf (n : Nat) (f : Nat → UInt8) : ByteArray := ByteArray.mk (Array.ofFn (n := n) fun i => f i.val)

def srcData : ByteArray := bytesOf 165 fun i =>
  if i == 0 then 12 else if i == 32 then 14 else if i == 64 then 232 else if i == 65 then 3
  else if i == 108 then 1 else 0

def dstData : ByteArray := bytesOf 165 fun i =>
  if i == 0 then 12 else if i == 32 then 15 else if i == 64 then 5 else if i == 108 then 1 else 0

def mintData : ByteArray := bytesOf 82 fun i =>
  if i == 36 then 237 else if i == 37 then 3 else if i == 44 then 6 else if i == 45 then 1 else 0

def aSrc : ChainAcct := { key := kSrc, owner := splTokenProgId, lamports := 2039280, data := srcData }
def aMint : ChainAcct := { key := kMint, owner := splTokenProgId, lamports := 1461600, data := mintData }
def aDst : ChainAcct := { key := kDst, owner := splTokenProgId, lamports := 2039280, data := dstData }
def aPayer : ChainAcct := { key := kPayer, owner := Pubkey.zero, lamports := 1000000, data := ByteArray.empty }

def chain4 (a1 a2 a3 a4 : ChainAcct) : Chain :=
  { accts := fun k => if k == a1.key then some a1 else if k == a2.key then some a2
      else if k == a3.key then some a3 else if k == a4.key then some a4 else none
    keysConsistent := by
      intro k a h
      try dsimp only at h
      split at h
      · rename_i e; cases h; exact (eq_of_beq e).symm
      · split at h
        · rename_i e; cases h; exact (eq_of_beq e).symm
        · split at h
          · rename_i e; cases h; exact (eq_of_beq e).symm
          · split at h
            · rename_i e; cases h; exact (eq_of_beq e).symm
            · cases h }

def chain : Chain := chain4 aSrc aMint aDst aPayer

def ixData : ByteArray := ByteArray.mk #[12, 250, 0, 0, 0, 0, 0, 0, 0, 6]

def input : ByteArray := fourRegion chain kSrc kMint kDst kPayer false true [kPayer] ixData

def isRet : Res → Bool
  | .ok _ d => rd .b8 d 160 == 750 && rd .b8 d 21088 == 255
  | _ => false

theorem stack_size (inp : ByteArray) : (Check.mem0 inp).stack.data.size = 262144 := by
  show (Array.replicate (4096 * 64) (0 : UInt8)).size = 262144
  first
    | exact Array.size_replicate ..
    | simp
    | rw [Array.size_replicate]

theorem layout0 (inp : ByteArray) : Layout (Check.mem0 inp) inp :=
  ⟨rfl, by rw [stack_size]; decide, rfl, rfl, rfl⟩

theorem frame0 (inp : ByteArray) : Frame (Check.mem0 inp) (Check.mem0 inp).stack.data 0x200001000 4096 :=
  ⟨rfl, rfl, by decide, by decide, by rw [stack_size]; decide⟩

theorem transfer_witness (sys : SyscallHandler) (rentMin : Nat) :
    ∃ prog o d, load elf = .ok prog ∧
      Reaches prog sys (mkSt 0 0x400000000 0 0 0 0 0 0 0 0 0x200001000 225 200000 #[] (Check.mem0 input)) o ∧
      view o = .ok 0 d ∧ rd .b8 d 160 = 750 ∧ rd .b8 d 21088 = 255 ∧
      ∀ k, TokenProgramRule chain.acctOrEmpty rentMin [kPayer] (chain.acctOrEmpty k)
        ((commitIx chain (fourMetas kSrc kMint kDst kPayer false true) [kPayer]
          (after (serializeTx chain (fourMetas kSrc kMint kDst kPayer false true) [kPayer] ixData splTokenProgId)
            d 41826)).accts k) := by
  have hN : padOf (chain.acctOrEmpty kPayer).data.size + 41816 + ixData.size = 41826 := by native_decide
  have hk : isRet (transferCheckedSpec input) = true := by native_decide
  obtain ⟨p, o, hp, _, hr, hv, h⟩ :=
    four_accounts_join sys (Check.mem0 input) 200000 (Check.mem0 input).stack.data 4096 0 0 0 0 0 0 0 0 0
      0x200001000 chain kSrc kMint kDst kPayer false true [kPayer] ixData rentMin
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by native_decide) (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide)
      ⟨by native_decide, by native_decide, by native_decide, by native_decide⟩
      (layout0 input) (frame0 input) (by native_decide)
  rcases h with ⟨code, custom, hE⟩ | ⟨d, hd, h⟩
  · have e : transferCheckedSpec input = .err code custom := hv.symm.trans hE
    rw [e] at hk
    have hk' : false = true := hk
    cases hk'
  · have e : transferCheckedSpec input = .ok 0 d := hv.symm.trans hd
    rw [e] at hk
    have hk' : (rd .b8 d 160 == 750 && rd .b8 d 21088 == 255) = true := hk
    have hk2 : (rd .b8 d 160 == 750) = true ∧ (rd .b8 d 21088 == 255) = true := by
      rw [Bool.and_eq_true] at hk'
      exact hk'
    refine ⟨p, o, d, hp, hr, hd, eq_of_beq hk2.1, eq_of_beq hk2.2, ?_⟩
    exact h
      (after (serializeTx chain (fourMetas kSrc kMint kDst kPayer false true) [kPayer] ixData splTokenProgId) d
        41826)
      (fun i hi => after_agree _ d 41826 (by decide) i (Nat.lt_of_lt_of_eq hi hN))

def wIx : CompiledIx := { programIdIdx := 4, acctIdxs := [1, 3, 2, 0], data := ixData }

def wMsg : SolanaMessage :=
  { numRequiredSignatures := 1, numReadonlySigned := 0, numReadonlyUnsigned := 2,
    accountKeys := [kPayer, kSrc, kDst, kMint, splTokenProgId],
    instructions := [wIx] }

abbrev wVerify : Ed25519Verifier := fun _ _ _ => True

theorem w_metas : toTxAccMetas wMsg wIx = fourMetas kSrc kMint kDst kPayer false true := by
  first
    | rfl
    | decide

theorem w_crypto : Ed25519CryptoAssumptions wVerify (fun _ => False) (fun _ => True) :=
  ⟨fun _ _ _ h => False.elim h, fun _ _ _ h _ => h trivial⟩

theorem w_bounded : ChainDataBounded chain := by
  intro k a h
  have h' : (if k == aSrc.key then some aSrc else if k == aMint.key then some aMint
      else if k == aDst.key then some aDst else if k == aPayer.key then some aPayer else none) = some a := h
  split at h'
  · cases h'; native_decide
  · split at h'
    · cases h'; native_decide
    · split at h'
      · cases h'; native_decide
      · split at h'
        · cases h'; native_decide
        · cases h'

theorem keys_nodup : [kPayer, kSrc, kDst, kMint, splTokenProgId].Nodup := by
  first
    | decide
    | exact List.nodup_cons.mpr ⟨by decide, List.nodup_cons.mpr ⟨by decide, List.nodup_cons.mpr ⟨by decide,
        List.nodup_cons.mpr ⟨by decide, List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩⟩⟩⟩⟩
    | (simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil]
       decide)

theorem w_sanitized : SanitizedTx wVerify ByteArray.empty chain wMsg [ByteArray.empty] where
  keysNodup := by
    show [kPayer, kSrc, kDst, kMint, splTokenProgId].Nodup
    exact keys_nodup
  keysBounded := by decide
  numSigsLeKeys := by decide
  roSignedLeSigs := by decide
  roUnsignedLeUn := by decide
  sigsLenEq := rfl
  sigsValid := fun _ _ => trivial
  ixsValid := by
    intro ix h
    have e : ix = wIx := List.mem_singleton.mp h
    subst e
    refine ⟨by decide, ?_, by decide, by decide⟩
    intro idx hidx
    have hidx' : idx = 1 ∨ idx = 3 ∨ idx = 2 ∨ idx = 0 := by
      have h4 : idx ∈ [1, 3, 2, 0] := hidx
      simpa using h4
    first
      | (show idx < 5
         omega)
      | (rcases hidx' with rfl | rfl | rfl | rfl <;> decide)
  chainDataBound := w_bounded

theorem field_witness (sys : SyscallHandler) (isProgPda : Pubkey → Prop) :
    ∃ prog o d, load elf = .ok prog ∧
      Reaches prog sys (mkSt 0 0x400000000 0 0 0 0 0 0 0 0 0x200001000 225 200000 #[] (Check.mem0 input)) o ∧
      view o = .ok 0 d ∧ rd .b8 d 160 = 750 ∧ rd .b8 d 21088 = 255 ∧
      ∃ signers : List Pubkey,
        ExternalSignersValid (fun _ => False) isProgPda (fun _ => True) signers ∧
        (∀ k, TokenProgramRule chain.acctOrEmpty (rentExemptMinBalance chain.rent 165) signers
          (chain.acctOrEmpty k)
          ((commitIx chain (toTxAccMetas wMsg wIx) (msgSigners wMsg)
            (after (serializeTx chain (toTxAccMetas wMsg wIx) (msgSigners wMsg) wIx.data splTokenProgId) d
              (padOf (chain.acctOrEmpty kPayer).data.size + 41816 + wIx.data.size))).accts k)) := by
  have hk : isRet (transferCheckedSpec input) = true := by native_decide
  obtain ⟨p, o, hp, _, hr, hv, h⟩ :=
    four_accounts_field sys (Check.mem0 input) 200000 (Check.mem0 input).stack.data 4096 0 0 0 0 0 0 0 0 0
      0x200001000 (isProgPda := isProgPda) chain wMsg [ByteArray.empty] wIx w_sanitized w_crypto
      (show wIx ∈ [wIx] from List.Mem.head _) kSrc kMint kDst kPayer false true w_metas
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide)
      ⟨by native_decide, by native_decide, by native_decide, by native_decide⟩
      (layout0 input) (frame0 input) (by native_decide)
  rcases h with ⟨code, custom, hE⟩ | ⟨d, hd, h⟩
  · have e : transferCheckedSpec input = .err code custom := hv.symm.trans hE
    rw [e] at hk
    have hk' : false = true := hk
    cases hk'
  · have e : transferCheckedSpec input = .ok 0 d := hv.symm.trans hd
    rw [e] at hk
    have hk' : (rd .b8 d 160 == 750 && rd .b8 d 21088 == 255) = true := hk
    have hk2 : (rd .b8 d 160 == 750) = true ∧ (rd .b8 d 21088 == 255) = true := by
      rw [Bool.and_eq_true] at hk'
      exact hk'
    exact ⟨p, o, d, hp, hr, hd, eq_of_beq hk2.1, eq_of_beq hk2.2, h⟩

open Bytes.TransferCheckedSelf (viewS transferCheckedSelfSpec)

def srcSelfData : ByteArray := bytesOf 165 fun i =>
  if i == 0 then 12 else if i == 32 then 11 else if i == 64 then 232 else if i == 65 then 3
  else if i == 108 then 1 else 0

def aSrcSelf : ChainAcct := { key := kSrc, owner := splTokenProgId, lamports := 2039280, data := srcSelfData }

def chainP : Chain := chain4 aSrcSelf aMint aDst aPayer

def inputP : ByteArray := payRegion chainP kSrc kMint kDst false true [kPayer, kSrc] ixData

def pIx : CompiledIx := { programIdIdx := 4, acctIdxs := [1, 3, 2, 1], data := ixData }

def pMsg : SolanaMessage :=
  { numRequiredSignatures := 2, numReadonlySigned := 0, numReadonlyUnsigned := 2,
    accountKeys := [kPayer, kSrc, kDst, kMint, splTokenProgId],
    instructions := [pIx] }

theorem p_metas : toTxAccMetas pMsg pIx = payMetas kSrc kMint kDst false true := by
  first
    | rfl
    | decide

theorem p_bounded : ChainDataBounded chainP := by
  intro k a h
  have h' : (if k == aSrcSelf.key then some aSrcSelf else if k == aMint.key then some aMint
      else if k == aDst.key then some aDst else if k == aPayer.key then some aPayer else none) = some a := h
  split at h'
  · cases h'; native_decide
  · split at h'
    · cases h'; native_decide
    · split at h'
      · cases h'; native_decide
      · split at h'
        · cases h'; native_decide
        · cases h'

theorem p_ixs (ix : CompiledIx) (h : ix ∈ pMsg.instructions) :
    ix.programIdIdx < pMsg.accountKeys.length ∧ (∀ idx ∈ ix.acctIdxs, idx < pMsg.accountKeys.length) ∧
      ix.acctIdxs.length ≤ 255 ∧ ix.data.size ≤ 1232 := by
  have e : ix = pIx := List.mem_singleton.mp h
  subst e
  refine ⟨by decide, ?_, by decide, by decide⟩
  intro idx hidx
  have h4 : idx ∈ [1, 3, 2, 1] := hidx
  have hidx' : idx ≤ 3 := by
    rcases List.mem_cons.mp h4 with h1 | h4
    · rw [h1]; decide
    rcases List.mem_cons.mp h4 with h1 | h4
    · rw [h1]; decide
    rcases List.mem_cons.mp h4 with h1 | h4
    · rw [h1]; decide
    rcases List.mem_cons.mp h4 with h1 | h4
    · rw [h1]; decide
    · cases h4
  exact Nat.lt_of_le_of_lt hidx' (by decide)

theorem p_sanitized :
    SanitizedTx wVerify ByteArray.empty chainP pMsg [ByteArray.empty, ByteArray.empty] :=
  ⟨keys_nodup, by decide, by decide, by decide, by decide, rfl, fun _ _ => trivial, p_ixs, p_bounded⟩

theorem pay_out_witness (sys : SyscallHandler) (isProgPda : Pubkey → Prop) :
    ∃ prog o d, load elf = .ok prog ∧
      Reaches prog sys (mkSt 0 0x400000000 0 0 0 0 0 0 0 0 0x200001000 225 200000 #[] (Check.mem0 inputP)) o ∧
      viewS o = .ok 0 d ∧ rd .b8 d 160 = 750 ∧ rd .b8 d 21088 = 255 ∧
      ∃ signers : List Pubkey,
        ExternalSignersValid (fun _ => False) isProgPda (fun _ => True) signers ∧
        (∀ k, TokenProgramRule chainP.acctOrEmpty (rentExemptMinBalance chainP.rent 165) signers
          (chainP.acctOrEmpty k)
          ((commitIx chainP (toTxAccMetas pMsg pIx) (msgSigners pMsg)
            (after (serializeTx chainP (toTxAccMetas pMsg pIx) (msgSigners pMsg) pIx.data splTokenProgId) d
              (31488 + pIx.data.size))).accts k)) := by
  have hk : isRet (transferCheckedSelfSpec inputP) = true := by native_decide
  obtain ⟨p, o, hp, _, hr, hv, h⟩ :=
    pay_out_field sys (Check.mem0 inputP) 200000 (Check.mem0 inputP).stack.data 4096 0 0 0 0 0 0 0 0 0
      0x200001000 (isProgPda := isProgPda) chainP pMsg [ByteArray.empty, ByteArray.empty] pIx p_sanitized w_crypto
      (show pIx ∈ [pIx] from List.Mem.head _) kSrc kMint kDst false true p_metas
      (by decide) (by decide) (by decide)
      (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide)
      ⟨by native_decide, by native_decide, by native_decide, by native_decide⟩
      (layout0 inputP) (frame0 inputP) (by native_decide)
  rcases h with ⟨code, custom, hE⟩ | ⟨d, hd, h⟩
  · have e : transferCheckedSelfSpec inputP = .err code custom := hv.symm.trans hE
    rw [e] at hk
    have hk' : false = true := hk
    cases hk'
  · have e : transferCheckedSelfSpec inputP = .ok 0 d := hv.symm.trans hd
    rw [e] at hk
    have hk' : (rd .b8 d 160 == 750 && rd .b8 d 21088 == 255) = true := hk
    have hk2 : (rd .b8 d 160 == 750) = true ∧ (rd .b8 d 21088 == 255) = true := by
      rw [Bool.and_eq_true] at hk'
      exact hk'
    exact ⟨p, o, d, hp, hr, hd, eq_of_beq hk2.1, eq_of_beq hk2.2, h⟩

theorem pay_out_works_witness (sys : SyscallHandler) :
    ∃ prog o d, load elf = .ok prog ∧
      Reaches prog sys (mkSt 0 0x400000000 0 0 0 0 0 0 0 0 0x200001000 225 200000 #[] (Check.mem0 inputP)) o ∧
      viewS o = .ok 0 d ∧
      ∀ sPost : SvmState,
        (∀ i, i < 31488 + ixData.size → sPost.mem (ACC_MEM_LO + UInt64.ofNat i) = d.get! i) →
        Paid chainP (commitIx chainP (payMetas kSrc kMint kDst false true) [kPayer, kSrc] sPost)
          kSrc kMint kDst 250 := by
  have facts : SplTransferFacts (chainP.acctOrEmpty kSrc) (chainP.acctOrEmpty kMint) (chainP.acctOrEmpty kDst)
      kMint kSrc 250 6 :=
    ⟨by native_decide, by native_decide, by native_decide, by native_decide, by native_decide, by native_decide,
      by native_decide, by native_decide, by native_decide, by native_decide, by native_decide, by native_decide,
      by native_decide, by native_decide, by native_decide, by native_decide, by native_decide, by native_decide,
      by native_decide, by native_decide⟩
  obtain ⟨p, o, d, hp, _, hr, hv, h⟩ :=
    pay_out_works sys (Check.mem0 inputP) 200000 (Check.mem0 inputP).stack.data 4096 0 0 0 0 0 0 0 0 0
      0x200001000 chainP kSrc kMint kDst false true [kPayer, kSrc] ixData 250 6
      (by decide) (by decide) (by decide) facts (.inl (by native_decide)) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide) (by native_decide)
      (layout0 inputP) (frame0 inputP) (by native_decide)
  exact ⟨p, o, d, hp, hr, hv, h⟩

theorem four_accounts_works_witness (sys : SyscallHandler) :
    ∃ prog o d, load elf = .ok prog ∧
      Reaches prog sys (mkSt 0 0x400000000 0 0 0 0 0 0 0 0 0x200001000 225 200000 #[] (Check.mem0 input)) o ∧
      view o = .ok 0 d ∧
      ∀ sPost : SvmState,
        (∀ i, i < padOf (chain.acctOrEmpty kPayer).data.size + 41816 + ixData.size →
          sPost.mem (ACC_MEM_LO + UInt64.ofNat i) = d.get! i) →
        PaidBy chain (commitIx chain (fourMetas kSrc kMint kDst kPayer false true) [kPayer] sPost)
          kSrc kMint kDst kPayer 250 := by
  have facts : SplTransferFacts (chain.acctOrEmpty kSrc) (chain.acctOrEmpty kMint) (chain.acctOrEmpty kDst)
      kMint kPayer 250 6 :=
    ⟨by native_decide, by native_decide, by native_decide, by native_decide, by native_decide, by native_decide,
      by native_decide, by native_decide, by native_decide, by native_decide, by native_decide, by native_decide,
      by native_decide, by native_decide, by native_decide, by native_decide, by native_decide, by native_decide,
      by native_decide, by native_decide⟩
  obtain ⟨p, o, d, hp, _, hr, hv, h⟩ :=
    four_accounts_works sys (Check.mem0 input) 200000 (Check.mem0 input).stack.data 4096 0 0 0 0 0 0 0 0 0
      0x200001000 chain kSrc kMint kDst kPayer false true [kPayer] ixData 250 6
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      facts (.inl (by native_decide)) (by native_decide) (by native_decide)
      (fun h => absurd h (by native_decide))
      (by native_decide) (by native_decide) (by native_decide) (by native_decide)
      (layout0 input) (frame0 input) (by native_decide)
  exact ⟨p, o, d, hp, hr, hv, h⟩

end Bytes.Witness
