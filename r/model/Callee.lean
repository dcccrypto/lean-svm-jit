import Works
import LeanSVM.Verify.EndAccepted
import LeanSVM.Verify.CommitLift
import LeanSVM.Verify.MemBytes

open LeanSvmJit.Sbpf Bytes Bytes.Token Bytes.Move Bytes.TransferCheckedSelf Bytes.Rule Bytes.Join Bytes.Works
open LeanSVM (ACC_MEM_LO SvmState CpiInvocation)
open LeanSVM.Verify (ChainAcct Pubkey byteArrayRead byteArrayReadU32 byteArrayReadU64 byteArrayReadPubkey
  splTokenProgId Chain TxAccMeta txAccSpecs serializeTx serializeTxWithCpi VerifyCpiHandler SerializedAccSpec
  accOffsetNat totalAccsBytes accPtr readByteArray readChainAcctFromSlot commitIx Transferred AgaveTxBounds
  EndAccepted SyncsAccepted SyncAccepted GrowsWithinLimit GivesAwayOnlyEmpty lastSynced pubkeyToBytes u64Byte)
open LeanSVM.Verify.ConstructiveChainAuto (SplTransferFacts)

namespace Bytes.Callee

set_option maxRecDepth 65536

def metasOf (accounts : List (Pubkey × Bool × Bool)) : List TxAccMeta :=
  accounts.map fun a => { key := a.1, isWritable := a.2.1 }

def instrStart (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (data : ByteArray) (progId : Pubkey)
    (cpi : VerifyCpiHandler) (linked : List (List UInt8))
    (returns : (UInt64 → UInt8) → CpiInvocation → Option (List UInt8 × List UInt8)) : SvmState :=
  { serializeTxWithCpi c metas signers data progId cpi with
    linkedCalleeProgs := linked, cpiReturnDataHandler := returns }

def paysOut (vault mint dest : Pubkey) : List (Pubkey × Bool × Bool) :=
  [(vault, true, false), (mint, false, false), (dest, true, false), (vault, false, true)]

def tcData (amt : UInt64) (dec : UInt8) : List UInt8 :=
  12 :: (LeanSVM.Verify.u64ToLeBytes amt ++ [dec])

theorem metas_pay (vault mint dest : Pubkey) :
    metasOf (paysOut vault mint dest) = payMetas vault mint dest false false := rfl

theorem start_region (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (inner : VerifyCpiHandler) (linked : List (List UInt8))
    (returns : (UInt64 → UInt8) → CpiInvocation → Option (List UInt8 × List UInt8)) (n : Nat) :
    region (instrStart c metas signers ix splTokenProgId inner linked returns) n =
      region (serializeTx c metas signers ix splTokenProgId) n := by
  first
    | rfl
    | (unfold region readByteArray; rfl)
    | simp [region, readByteArray, instrStart, serializeTxWithCpi]

theorem ix_reads {ix : ByteArray} {amt : UInt64} {dec : UInt8} (h : ix.data.toList = tcData amt dec) :
    ix.size = 10 ∧ byteArrayRead ix 0 = 12 ∧ byteArrayReadU64 ix 1 = amt ∧ byteArrayRead ix 9 = dec := by
  have e : ix = ByteArray.mk (tcData amt dec).toArray := by
    cases ix with
    | mk data => exact congrArg ByteArray.mk (Array.ext' (xs := data) (ys := (tcData amt dec).toArray) h)
  rw [e]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rfl
  · first
      | rfl
      | (rw [byteArrayRead_get!]; rfl)
  · apply LeanSVM.Verify.MemBytes.byteArrayReadU64_of_word
    intro k hk
    have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
    rcases hk' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | rfl
      | (rw [byteArrayRead_get!]; rfl)
  · first
      | rfl
      | (rw [byteArrayRead_get!]; rfl)

theorem bounds_pay (c : Chain) (kS kM kD : Pubkey) (wM wA : Bool) (signers : List Pubkey) (ix : ByteArray)
    (hSM : kS ≠ kM) (hSD : kS ≠ kD) (hMD : kM ≠ kD)
    (sizeS : (c.acctOrEmpty kS).data.size = 165) (sizeM : (c.acctOrEmpty kM).data.size = 82)
    (sizeD : (c.acctOrEmpty kD).data.size = 165) (ixSmall : ix.size < 2 ^ 32) :
    AgaveTxBounds c (payMetas kS kM kD wM wA) signers ix := by
  have hspecs := pay_specs c kS kM kD wM wA signers hSM hSD hMD
  obtain ⟨o1, o2, o3, o4⟩ := off_pay c kS kM kD wM wA signers sizeS sizeM sizeD
  have hTot : totalAccsBytes (paySpecs c kS kM kD wM wA signers) = 31440 := o4
  have hDS : ∀ m ∈ payMetas kS kM kD wM wA,
      (c.acctOrEmpty m.key).data.size + LeanSVM.ABI.accStrideRoundAdd.toNat < 2 ^ 64 :=
    forall_pay (P := fun m => (c.acctOrEmpty m.key).data.size + LeanSVM.ABI.accStrideRoundAdd.toNat < 2 ^ 64)
      (show (c.acctOrEmpty kS).data.size + 10343 < 2 ^ 64 from by omega)
      (show (c.acctOrEmpty kM).data.size + 10343 < 2 ^ 64 from by omega)
      (show (c.acctOrEmpty kD).data.size + 10343 < 2 ^ 64 from by omega)
      (show (c.acctOrEmpty kS).data.size + 10343 < 2 ^ 64 from by omega)
  have hNW : ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs c (payMetas kS kM kD wM wA) signers) + 8 + ix.size
      + 32 < 2 ^ 64 := by
    rw [hspecs, hTot]
    have hA : ACC_MEM_LO.toNat = 17179869184 := rfl
    omega
  unfold AgaveTxBounds
  exact ⟨show 4 ≤ 255 from by omega, hDS, hNW⟩

theorem syncs_same (program : List UInt8) {a a' : ChainAcct} (ho : a'.owner = a.owner)
    (hs : a'.data.size = a.data.size) :
    SyncsAccepted program (LeanSVM.Verify.CpiAccountSnapshot.of a) []
      (LeanSVM.Verify.CpiAccountSnapshot.of a') := by
  unfold SyncsAccepted
  refine ⟨?_, ?_⟩
  · intro made hm
    first
      | cases hm
      | exact absurd hm List.not_mem_nil
      | exact absurd hm (by simp)
  · have hl : lastSynced [] (LeanSVM.Verify.CpiAccountSnapshot.of a) = LeanSVM.Verify.CpiAccountSnapshot.of a :=
      rfl
    rw [hl]
    unfold SyncAccepted GrowsWithinLimit GivesAwayOnlyEmpty
    refine ⟨fun hne => absurd ?_ hne, fun hne => absurd ?_ hne⟩
    · show (LeanSVM.Verify.CpiAccountSnapshot.of a').data.length = (LeanSVM.Verify.CpiAccountSnapshot.of a).data.length
      first
        | exact hs
        | (simp only [LeanSVM.Verify.CpiAccountSnapshot.of, Array.length_toList]; exact hs)
    · show pubkeyToBytes a'.owner = pubkeyToBytes a.owner
      rw [ho]

theorem accepted_of_region (c : Chain) (kS kM kD : Pubkey) (wM wA : Bool) (signers : List Pubkey)
    (n : Nat) (inp d : ByteArray) (hn : 31488 ≤ n)
    (hSM : kS ≠ kM) (hSD : kS ≠ kD) (hMD : kM ≠ kD)
    (S : Join.Serialized c kS kM kD signers inp) (sizeM : (c.acctOrEmpty kM).data.size = 82)
    (P3 : ∀ j, (j < 160 ∨ 168 ≤ j) → (j < 21088 ∨ 21096 ≤ j) → d.get! j = inp.get! j)
    (post : SvmState) (hpost : Agree post d n) (calls : post.cpiCalls = []) :
    EndAccepted c (payMetas kS kM kD wM wA) signers splTokenProgId post := by
  have lS : rd .b8 d 88 = 165 :=
    (TransferChecked.r64_congr d inp 88 (fun i h1 h2 => P3 i (by omega) (by omega))).trans S.guard.hq2
  have lD : rd .b8 d 21016 = 165 :=
    (TransferChecked.r64_congr d inp 21016 (fun i h1 h2 => P3 i (by omega) (by omega))).trans S.guard.hq6
  have hBS : At d 48 80 96 (readChainAcctFromSlot post kS (ACC_MEM_LO + UInt64.ofNat 8) false) :=
    at_post (o := 8) hpost (by omega) lS kS false
  have hBD : At d 20976 21008 21024 (readChainAcctFromSlot post kD (ACC_MEM_LO + UInt64.ofNat 20936) false) :=
    at_post (o := 20936) hpost (by omega) lD kD false
  have aS : AmountOnly (c.acctOrEmpty kS) (readChainAcctFromSlot post kS (ACC_MEM_LO + UInt64.ofNat 8) false) :=
    amount_only S.src hBS (pk_congr d inp 48 (fun i h1 h2 => P3 i (by omega) (by omega)))
      (TransferChecked.r64_congr d inp 80 (fun i h1 h2 => P3 i (by omega) (by omega)))
      (fun i hi h => P3 (96 + i) (by omega) (by omega))
  have aD : AmountOnly (c.acctOrEmpty kD)
      (readChainAcctFromSlot post kD (ACC_MEM_LO + UInt64.ofNat 20936) false) :=
    amount_only S.dst hBD (pk_congr d inp 20976 (fun i h1 h2 => P3 i (by omega) (by omega)))
      (TransferChecked.r64_congr d inp 21008 (fun i h1 h2 => P3 i (by omega) (by omega)))
      (fun i hi h => P3 (21024 + i) (by omega) (by omega))
  obtain ⟨oM, _, dM⟩ :=
    Join.slot_keep hpost S.mint (by omega) (by omega) (fun i h1 h2 => P3 i (by omega) (by omega)) kM false
  have sS := stride_full c (payMetas kS kM kD wM wA) signers kS 165 10504 S.src.size (by decide)
  have sM := stride_full c (payMetas kS kM kD wM wA) signers kM 82 10424 sizeM (by decide)
  have o1 : accOffsetNat (paySpecs c kS kM kD wM wA signers) 1 = 10504 := by
    show (full c (payMetas kS kM kD wM wA) signers kS).stride.toNat + 0 = 10504
    rw [sS] <;> rfl
  have o2 : accOffsetNat (paySpecs c kS kM kD wM wA signers) 2 = 20928 := by
    show (full c (payMetas kS kM kD wM wA) signers kS).stride.toNat +
      ((full c (payMetas kS kM kD wM wA) signers kM).stride.toNat + 0) = 20928
    rw [sS, sM] <;> rfl
  have p0 : accPtr ACC_MEM_LO (paySpecs c kS kM kD wM wA signers) 0 = ACC_MEM_LO + UInt64.ofNat 8 :=
    ptr_at (n := 0) rfl (by decide)
  have p1 : accPtr ACC_MEM_LO (paySpecs c kS kM kD wM wA signers) 1 = ACC_MEM_LO + UInt64.ofNat 10512 :=
    ptr_at o1 (by decide)
  have p2 : accPtr ACC_MEM_LO (paySpecs c kS kM kD wM wA signers) 2 = ACC_MEM_LO + UInt64.ofNat 20936 :=
    ptr_at o2 (by decide)
  unfold EndAccepted
  rw [pay_specs c kS kM kD wM wA signers hSM hSD hMD]
  intro slot hmem hdup
  have hmem' : slot ∈ ([(((⟨kS, true⟩ : TxAccMeta), full c (payMetas kS kM kD wM wA) signers kS), 0),
      (((⟨kM, wM⟩ : TxAccMeta), full c (payMetas kS kM kD wM wA) signers kM), 1),
      (((⟨kD, true⟩ : TxAccMeta), full c (payMetas kS kM kD wM wA) signers kD), 2),
      (((⟨kS, wA⟩ : TxAccMeta), ({ isDup := true, dupIdx := UInt8.ofNat 0 } : SerializedAccSpec)), 3)] :
        List ((TxAccMeta × SerializedAccSpec) × Nat)) := hmem
  rcases List.mem_cons.mp hmem' with rfl | hmem'
  · show SyncsAccepted (pubkeyToBytes splTokenProgId) (LeanSVM.Verify.CpiAccountSnapshot.of (c.acctOrEmpty kS))
      post.cpiCalls (LeanSVM.Verify.CpiAccountSnapshot.of
        (readChainAcctFromSlot post kS (accPtr ACC_MEM_LO (paySpecs c kS kM kD wM wA signers) 0) false))
    rw [p0, calls]
    exact syncs_same _ aS.owner aS.size
  rcases List.mem_cons.mp hmem' with rfl | hmem'
  · show SyncsAccepted (pubkeyToBytes splTokenProgId) (LeanSVM.Verify.CpiAccountSnapshot.of (c.acctOrEmpty kM))
      post.cpiCalls (LeanSVM.Verify.CpiAccountSnapshot.of
        (readChainAcctFromSlot post kM (accPtr ACC_MEM_LO (paySpecs c kS kM kD wM wA signers) 1) false))
    rw [p1, calls]
    exact syncs_same _ oM (congrArg ByteArray.size dM)
  rcases List.mem_cons.mp hmem' with rfl | hmem'
  · show SyncsAccepted (pubkeyToBytes splTokenProgId) (LeanSVM.Verify.CpiAccountSnapshot.of (c.acctOrEmpty kD))
      post.cpiCalls (LeanSVM.Verify.CpiAccountSnapshot.of
        (readChainAcctFromSlot post kD (accPtr ACC_MEM_LO (paySpecs c kS kM kD wM wA signers) 2) false))
    rw [p2, calls]
    exact syncs_same _ aD.owner aD.size
  rcases List.mem_cons.mp hmem' with rfl | hmem'
  · first
      | exact absurd hdup (by decide)
      | cases hdup
  · first
      | cases hmem'
      | exact absurd hmem' List.not_mem_nil

theorem pays_out_callee (sys : SyscallHandler) (m : GuestMem) (cu : Int64) (stk : ByteArray) (fp : Nat)
    (x0 x2 x3 x4 x5 x6 x7 x8 x9 x10 : UInt64)
    (c : Chain) (vault mint dest : Pubkey) (amt : UInt64) (dec : UInt8)
    (hVD : vault ≠ dest)
    (facts : SplTransferFacts (c.acctOrEmpty vault) (c.acctOrEmpty mint) (c.acctOrEmpty dest) mint vault amt dec)
    (tag01 : (c.acctOrEmpty vault).splDelegateOpt = 0 ∨ (c.acctOrEmpty vault).splDelegateOpt = 1)
    (inner : VerifyCpiHandler) (linked : List (List UInt8))
    (returns : (UInt64 → UInt8) → CpiInvocation → Option (List UInt8 × List UInt8))
    (signers : List Pubkey) (ix : ByteArray)
    (hdata : ix.data.toList = tcData amt dec)
    (hsigners : ∀ k, k ∈ signers ↔ ∃ w, (k, w, true) ∈ paysOut vault mint dest)
    (L : Layout m (region (instrStart c (metasOf (paysOut vault mint dest)) signers ix splTokenProgId inner linked
      returns) (31488 + ix.size)))
    (F : Frame m stk x10 fp) (hc : (218 : Int) ≤ cu.toInt) :
    AgaveTxBounds c (metasOf (paysOut vault mint dest)) signers ix ∧
    ∃ prog o d, load elf = .ok prog ∧ prog.entryPc = 225 ∧
      Reaches prog sys (mkSt x0 0x400000000 x2 x3 x4 x5 x6 x7 x8 x9 x10 225 cu #[] m) o ∧
      viewS o = .ok 0 d ∧
      ∀ post : SvmState,
        (∀ i, i < 31488 + ix.size → post.mem (ACC_MEM_LO + UInt64.ofNat i) = d.get! i) →
        post.cpiCalls = [] →
        EndAccepted c (metasOf (paysOut vault mint dest)) signers splTokenProgId post ∧
        Transferred c (commitIx c (metasOf (paysOut vault mint dest)) signers post) mint vault dest vault amt := by

  have hSM : vault ≠ mint := by
    intro h
    have h1 : (c.acctOrEmpty vault).data.size = 165 := facts.srcSize
    have h2 : (c.acctOrEmpty mint).data.size = 82 := facts.mintSize
    rw [h, h2] at h1
    exact absurd h1 (by decide)
  have hMD : mint ≠ dest := by
    intro h
    have h1 : (c.acctOrEmpty mint).data.size = 82 := facts.mintSize
    have h2 : (c.acctOrEmpty dest).data.size = 165 := facts.dstSize
    rw [h, h2] at h1
    exact absurd h1 (by decide)

  obtain ⟨ixSize, ixTag, ixAmt, ixDec⟩ := ix_reads hdata

  have hflag : ∃ w, (vault, w, true) ∈ paysOut vault mint dest := ⟨false, by
    first
      | exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      | simp [paysOut]⟩
  have hsig : vault ∈ signers := (hsigners vault).mpr hflag

  have L' : Layout m (payRegion c vault mint dest false false signers ix) :=
    Eq.mp (congrArg (Layout m) (start_region c (metasOf (paysOut vault mint dest)) signers ix inner linked returns
      (31488 + ix.size))) L
  obtain ⟨S, M⟩ := serialized_pay_both c vault mint dest false false signers ix hSM hVD hMD facts.srcSize
    facts.mintSize facts.dstSize (by omega) (by omega) ixTag
  have hsz : (payRegion c vault mint dest false false signers ix).size = 31488 + ix.size := region_size _ _
  obtain ⟨hspec, n205, kSo, kDo⟩ := region_accepts c vault mint dest signers ix
    (payRegion c vault mint dest false false signers ix) amt dec S M facts tag01 hsig ixSize ixAmt ixDec
  obtain ⟨p, o, hp, he, hr, hv⟩ :=
    transfer_checked_self_on_mainnet sys m (payRegion c vault mint dest false false signers ix) cu stk fp
      x0 x2 x3 x4 x5 x6 x7 x8 x9 x10 L' F hc S.guard
  obtain ⟨d, hfin, P1, P2, P3⟩ :=
    finish_plain amt (payRegion c vault mint dest false false signers ix) (by omega) n205 kSo kDo
  have hB : AgaveTxBounds c (payMetas vault mint dest false false) signers ix :=
    bounds_pay c vault mint dest false false signers ix hSM hVD hMD facts.srcSize facts.mintSize facts.dstSize
      (by omega)
  refine ⟨hB, p, o, d, hp, he, hr, hv.trans (hspec.trans hfin), fun post hpost calls => ⟨?_, ?_⟩⟩
  · show EndAccepted c (payMetas vault mint dest false false) signers splTokenProgId post
    exact accepted_of_region c vault mint dest false false signers (31488 + ix.size)
      (payRegion c vault mint dest false false signers ix) d (by omega) hSM hVD hMD S facts.mintSize P3 post hpost
      calls
  · show Transferred c (commitIx c (payMetas vault mint dest false false) signers post) mint vault dest vault amt
    have P := paid_of_region c vault mint dest false false signers amt (31488 + ix.size)
      (payRegion c vault mint dest false false signers ix) d (by omega) hSM hVD hMD S facts.mintSize facts.debit
      facts.credit P1 P2 P3 post hpost
    exact transferred_of facts P.src P.debit P.dst P.credit

end Bytes.Callee
