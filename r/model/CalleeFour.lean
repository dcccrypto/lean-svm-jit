import WorksFour
import Callee

open LeanSvmJit.Sbpf Bytes Bytes.Token Bytes.TransferChecked Bytes.Rule Bytes.Join Bytes.JoinFour Bytes.Callee
open LeanSVM (ACC_MEM_LO SvmState CpiInvocation)
open LeanSVM.Verify (ChainAcct Pubkey byteArrayRead byteArrayReadU32 byteArrayReadU64 byteArrayReadPubkey
  splTokenProgId splToken2022ProgId Chain TxAccMeta txAccSpecs serializeTx VerifyCpiHandler SerializedAccSpec
  accOffsetNat totalAccsBytes accPtr readChainAcctFromSlot commitIx Transferred AgaveTxBounds
  EndAccepted SyncsAccepted pubkeyToBytes)
open LeanSVM.Verify.ConstructiveChainAuto (SplTransferFacts)

namespace Bytes.CalleeFour

set_option maxRecDepth 65536

def paysIn (source mint vault authority : Pubkey) : List (Pubkey × Bool × Bool) :=
  [(source, true, false), (mint, false, false), (vault, true, false), (authority, false, true)]

theorem metas_in (source mint vault authority : Pubkey) :
    metasOf (paysIn source mint vault authority) = fourMetas source mint vault authority false false := rfl

theorem off_four (c : Chain) (kS kM kD kA : Pubkey) (wM wA : Bool) (signers : List Pubkey)
    (sizeS : (c.acctOrEmpty kS).data.size = 165) (sizeM : (c.acctOrEmpty kM).data.size = 82)
    (sizeD : (c.acctOrEmpty kD).data.size = 165) (sizeA : (c.acctOrEmpty kA).data.size ≤ 10485760) :
    accOffsetNat (fourSpecs c kS kM kD kA wM wA signers) 1 = 10504 ∧
    accOffsetNat (fourSpecs c kS kM kD kA wM wA signers) 2 = 20928 ∧
    accOffsetNat (fourSpecs c kS kM kD kA wM wA signers) 3 = 31432 ∧
    accOffsetNat (fourSpecs c kS kM kD kA wM wA signers) 4 = padOf (c.acctOrEmpty kA).data.size + 41768 := by
  have sS := stride_full c (fourMetas kS kM kD kA wM wA) signers kS 165 10504 sizeS (by decide)
  have sM := stride_full c (fourMetas kS kM kD kA wM wA) signers kM 82 10424 sizeM (by decide)
  have sD := stride_full c (fourMetas kS kM kD kA wM wA) signers kD 165 10504 sizeD (by decide)
  have sA := stride_any c (fourMetas kS kM kD kA wM wA) signers kA sizeA
  have w1 : (10504 : UInt64).toNat = 10504 := rfl
  have w2 : (10424 : UInt64).toNat = 10424 := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · show (full c (fourMetas kS kM kD kA wM wA) signers kS).stride.toNat + 0 = 10504
    rw [sS] <;> rfl
  · show (full c (fourMetas kS kM kD kA wM wA) signers kS).stride.toNat +
      ((full c (fourMetas kS kM kD kA wM wA) signers kM).stride.toNat + 0) = 20928
    rw [sS, sM] <;> rfl
  · show (full c (fourMetas kS kM kD kA wM wA) signers kS).stride.toNat +
      ((full c (fourMetas kS kM kD kA wM wA) signers kM).stride.toNat +
        ((full c (fourMetas kS kM kD kA wM wA) signers kD).stride.toNat + 0)) = 31432
    rw [sS, sM, sD] <;> rfl
  · show (full c (fourMetas kS kM kD kA wM wA) signers kS).stride.toNat +
      ((full c (fourMetas kS kM kD kA wM wA) signers kM).stride.toNat +
        ((full c (fourMetas kS kM kD kA wM wA) signers kD).stride.toNat +
          ((full c (fourMetas kS kM kD kA wM wA) signers kA).stride.toNat + 0))) =
      padOf (c.acctOrEmpty kA).data.size + 41768
    rw [sS, sM, sD, sA, w1, w2]
    omega

theorem bounds_four (c : Chain) (kS kM kD kA : Pubkey) (wM wA : Bool) (signers : List Pubkey) (ix : ByteArray)
    (hSM : kS ≠ kM) (hSD : kS ≠ kD) (hMD : kM ≠ kD) (hSA : kS ≠ kA) (hMA : kM ≠ kA) (hDA : kD ≠ kA)
    (sizeS : (c.acctOrEmpty kS).data.size = 165) (sizeM : (c.acctOrEmpty kM).data.size = 82)
    (sizeD : (c.acctOrEmpty kD).data.size = 165) (sizeA : (c.acctOrEmpty kA).data.size ≤ 10485760)
    (ixSmall : ix.size < 2 ^ 32) :
    AgaveTxBounds c (fourMetas kS kM kD kA wM wA) signers ix := by
  have hspecs := four_specs c kS kM kD kA wM wA signers hSM hSD hMD hSA hMA hDA
  have hPle : padOf (c.acctOrEmpty kA).data.size ≤ (c.acctOrEmpty kA).data.size + 7 := by
    unfold padOf
    omega
  obtain ⟨o1, o2, o3, o4⟩ := off_four c kS kM kD kA wM wA signers sizeS sizeM sizeD sizeA
  have hTot : totalAccsBytes (fourSpecs c kS kM kD kA wM wA signers) =
      padOf (c.acctOrEmpty kA).data.size + 41768 := o4
  have hDS : ∀ m ∈ fourMetas kS kM kD kA wM wA,
      (c.acctOrEmpty m.key).data.size + LeanSVM.ABI.accStrideRoundAdd.toNat < 2 ^ 64 :=
    forall_four (P := fun m => (c.acctOrEmpty m.key).data.size + LeanSVM.ABI.accStrideRoundAdd.toNat < 2 ^ 64)
      (m1 := ⟨kS, true⟩) (m2 := ⟨kM, wM⟩) (m3 := ⟨kD, true⟩) (m4 := ⟨kA, wA⟩)
      (show (c.acctOrEmpty kS).data.size + 10343 < 2 ^ 64 from by omega)
      (show (c.acctOrEmpty kM).data.size + 10343 < 2 ^ 64 from by omega)
      (show (c.acctOrEmpty kD).data.size + 10343 < 2 ^ 64 from by omega)
      (show (c.acctOrEmpty kA).data.size + 10343 < 2 ^ 64 from by omega)
  have hNW : ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs c (fourMetas kS kM kD kA wM wA) signers) + 8 + ix.size
      + 32 < 2 ^ 64 := by
    rw [hspecs, hTot]
    have hA : ACC_MEM_LO.toNat = 17179869184 := rfl
    omega
  unfold AgaveTxBounds
  exact ⟨show 4 ≤ 255 from by omega, hDS, hNW⟩

theorem accepted_of_region (c : Chain) (kS kM kD kA : Pubkey) (wM wA : Bool) (signers : List Pubkey)
    (n : Nat) (inp d : ByteArray) (hn : 31528 + (c.acctOrEmpty kA).data.size ≤ n)
    (hSM : kS ≠ kM) (hSD : kS ≠ kD) (hMD : kM ≠ kD) (hSA : kS ≠ kA) (hMA : kM ≠ kA) (hDA : kD ≠ kA)
    (S : JoinFour.Serialized c kS kM kD kA signers inp) (sizeM : (c.acctOrEmpty kM).data.size = 82)
    (sizeA : (c.acctOrEmpty kA).data.size ≤ 10485760)
    (P3 : ∀ j, (j < 160 ∨ 168 ≤ j) → (j < 21088 ∨ 21096 ≤ j) → d.get! j = inp.get! j)
    (post : SvmState) (hpost : Agree post d n) (calls : post.cpiCalls = []) :
    EndAccepted c (fourMetas kS kM kD kA wM wA) signers splTokenProgId post := by
  have lS : rd .b8 d 88 = 165 :=
    (r64_congr d inp 88 (fun i h1 h2 => P3 i (by omega) (by omega))).trans S.lenS
  have lD : rd .b8 d 21016 = 165 :=
    (r64_congr d inp 21016 (fun i h1 h2 => P3 i (by omega) (by omega))).trans S.lenD
  have hBS : At d 48 80 96 (readChainAcctFromSlot post kS (ACC_MEM_LO + UInt64.ofNat 8) false) :=
    at_post (o := 8) hpost (by omega) lS kS false
  have hBD : At d 20976 21008 21024 (readChainAcctFromSlot post kD (ACC_MEM_LO + UInt64.ofNat 20936) false) :=
    at_post (o := 20936) hpost (by omega) lD kD false
  have aS : Works.AmountOnly (c.acctOrEmpty kS)
      (readChainAcctFromSlot post kS (ACC_MEM_LO + UInt64.ofNat 8) false) :=
    Works.amount_only S.src hBS (pk_congr d inp 48 (fun i h1 h2 => P3 i (by omega) (by omega)))
      (r64_congr d inp 80 (fun i h1 h2 => P3 i (by omega) (by omega)))
      (fun i hi h => P3 (96 + i) (by omega) (by omega))
  have aD : Works.AmountOnly (c.acctOrEmpty kD)
      (readChainAcctFromSlot post kD (ACC_MEM_LO + UInt64.ofNat 20936) false) :=
    Works.amount_only S.dst hBD (pk_congr d inp 20976 (fun i h1 h2 => P3 i (by omega) (by omega)))
      (r64_congr d inp 21008 (fun i h1 h2 => P3 i (by omega) (by omega)))
      (fun i hi h => P3 (21024 + i) (by omega) (by omega))
  obtain ⟨oM, _, dM⟩ :=
    Join.slot_keep hpost S.mint (by omega) (by omega) (fun i h1 h2 => P3 i (by omega) (by omega)) kM false
  obtain ⟨oA, _, dA⟩ :=
    Join.slot_keep hpost S.auth (by omega) (by omega) (fun i h1 h2 => P3 i (by omega) (by omega)) kA false
  obtain ⟨o1, o2, o3, o4⟩ := off_four c kS kM kD kA wM wA signers S.src.size sizeM S.dst.size sizeA
  have p0 : accPtr ACC_MEM_LO (fourSpecs c kS kM kD kA wM wA signers) 0 = ACC_MEM_LO + UInt64.ofNat 8 :=
    ptr_at (n := 0) rfl (by decide)
  have p1 : accPtr ACC_MEM_LO (fourSpecs c kS kM kD kA wM wA signers) 1 = ACC_MEM_LO + UInt64.ofNat 10512 :=
    ptr_at o1 (by decide)
  have p2 : accPtr ACC_MEM_LO (fourSpecs c kS kM kD kA wM wA signers) 2 = ACC_MEM_LO + UInt64.ofNat 20936 :=
    ptr_at o2 (by decide)
  have p3 : accPtr ACC_MEM_LO (fourSpecs c kS kM kD kA wM wA signers) 3 = ACC_MEM_LO + UInt64.ofNat 31440 :=
    ptr_at o3 (by decide)
  unfold EndAccepted
  rw [four_specs c kS kM kD kA wM wA signers hSM hSD hMD hSA hMA hDA]
  intro slot hmem hdup
  have hmem' : slot ∈ ([(((⟨kS, true⟩ : TxAccMeta), full c (fourMetas kS kM kD kA wM wA) signers kS), 0),
      (((⟨kM, wM⟩ : TxAccMeta), full c (fourMetas kS kM kD kA wM wA) signers kM), 1),
      (((⟨kD, true⟩ : TxAccMeta), full c (fourMetas kS kM kD kA wM wA) signers kD), 2),
      (((⟨kA, wA⟩ : TxAccMeta), full c (fourMetas kS kM kD kA wM wA) signers kA), 3)] :
        List ((TxAccMeta × SerializedAccSpec) × Nat)) := hmem
  rcases List.mem_cons.mp hmem' with rfl | hmem'
  · show SyncsAccepted (pubkeyToBytes splTokenProgId) (LeanSVM.Verify.CpiAccountSnapshot.of (c.acctOrEmpty kS))
      post.cpiCalls (LeanSVM.Verify.CpiAccountSnapshot.of
        (readChainAcctFromSlot post kS (accPtr ACC_MEM_LO (fourSpecs c kS kM kD kA wM wA signers) 0) false))
    rw [p0, calls]
    exact syncs_same _ aS.owner aS.size
  rcases List.mem_cons.mp hmem' with rfl | hmem'
  · show SyncsAccepted (pubkeyToBytes splTokenProgId) (LeanSVM.Verify.CpiAccountSnapshot.of (c.acctOrEmpty kM))
      post.cpiCalls (LeanSVM.Verify.CpiAccountSnapshot.of
        (readChainAcctFromSlot post kM (accPtr ACC_MEM_LO (fourSpecs c kS kM kD kA wM wA signers) 1) false))
    rw [p1, calls]
    exact syncs_same _ oM (congrArg ByteArray.size dM)
  rcases List.mem_cons.mp hmem' with rfl | hmem'
  · show SyncsAccepted (pubkeyToBytes splTokenProgId) (LeanSVM.Verify.CpiAccountSnapshot.of (c.acctOrEmpty kD))
      post.cpiCalls (LeanSVM.Verify.CpiAccountSnapshot.of
        (readChainAcctFromSlot post kD (accPtr ACC_MEM_LO (fourSpecs c kS kM kD kA wM wA signers) 2) false))
    rw [p2, calls]
    exact syncs_same _ aD.owner aD.size
  rcases List.mem_cons.mp hmem' with rfl | hmem'
  · show SyncsAccepted (pubkeyToBytes splTokenProgId) (LeanSVM.Verify.CpiAccountSnapshot.of (c.acctOrEmpty kA))
      post.cpiCalls (LeanSVM.Verify.CpiAccountSnapshot.of
        (readChainAcctFromSlot post kA (accPtr ACC_MEM_LO (fourSpecs c kS kM kD kA wM wA signers) 3) false))
    rw [p3, calls]
    exact syncs_same _ oA (congrArg ByteArray.size dA)
  · first
      | cases hmem'
      | exact absurd hmem' List.not_mem_nil

theorem pays_in_callee (sys : SyscallHandler) (m : GuestMem) (cu : Int64) (stk : ByteArray) (fp : Nat)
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
    (hdata : ix.data.toList = tcData amt dec)
    (hsigners : ∀ k, k ∈ signers ↔ ∃ w, (k, w, true) ∈ paysIn source mint vault authority)
    (L : Layout m (region (instrStart c (metasOf (paysIn source mint vault authority)) signers ix splTokenProgId
      inner linked returns) (padOf (c.acctOrEmpty authority).data.size + 41816 + ix.size)))
    (F : Frame m stk x10 fp) (hc : (153 : Int) ≤ cu.toInt) :
    AgaveTxBounds c (metasOf (paysIn source mint vault authority)) signers ix ∧
    ∃ prog o d, load elf = .ok prog ∧ prog.entryPc = 225 ∧
      Reaches prog sys (mkSt x0 0x400000000 x2 x3 x4 x5 x6 x7 x8 x9 x10 225 cu #[] m) o ∧
      view o = .ok 0 d ∧
      ∀ post : SvmState,
        (∀ i, i < padOf (c.acctOrEmpty authority).data.size + 41816 + ix.size →
          post.mem (ACC_MEM_LO + UInt64.ofNat i) = d.get! i) →
        post.cpiCalls = [] →
        EndAccepted c (metasOf (paysIn source mint vault authority)) signers splTokenProgId post ∧
        Transferred c (commitIx c (metasOf (paysIn source mint vault authority)) signers post) mint source vault
          authority amt := by
  have hSM : source ≠ mint := by
    intro h
    have h1 : (c.acctOrEmpty source).data.size = 165 := facts.srcSize
    have h2 : (c.acctOrEmpty mint).data.size = 82 := facts.mintSize
    rw [h, h2] at h1
    exact absurd h1 (by decide)
  have hMV : mint ≠ vault := by
    intro h
    have h1 : (c.acctOrEmpty mint).data.size = 82 := facts.mintSize
    have h2 : (c.acctOrEmpty vault).data.size = 165 := facts.dstSize
    rw [h, h2] at h1
    exact absurd h1 (by decide)
  obtain ⟨ixSize, ixTag, ixAmt, ixDec⟩ := ix_reads hdata
  have hflag : ∃ w, (authority, w, true) ∈ paysIn source mint vault authority := ⟨false, by
    first
      | exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      | simp [paysIn]⟩
  have hsig : authority ∈ signers := (hsigners authority).mpr hflag
  have L' : Layout m (fourRegion c source mint vault authority false false signers ix) :=
    Eq.mp (congrArg (Layout m) (start_region c (metasOf (paysIn source mint vault authority)) signers ix inner
      linked returns (padOf (c.acctOrEmpty authority).data.size + 41816 + ix.size))) L
  obtain ⟨S, M⟩ := serialized_four_both c source mint vault authority false false signers ix hSM hSV hMV hSA hMA
    hVA facts.srcSize facts.mintSize facts.dstSize sizeA (by omega) (by omega) ixTag
  have hsz : (fourRegion c source mint vault authority false false signers ix).size =
      padOf (c.acctOrEmpty authority).data.size + 41816 + ix.size := region_size _ _
  have hPge : (c.acctOrEmpty authority).data.size ≤ padOf (c.acctOrEmpty authority).data.size := by
    unfold padOf
    omega
  obtain ⟨hspec, n205, kSo, kDo⟩ := WorksFour.region_accepts c source mint vault authority signers ix
    (fourRegion c source mint vault authority false false signers ix) amt dec S M facts tag01 hsig notMs ixSize
    ixAmt ixDec
  obtain ⟨p, o, hp, he, hr, hv⟩ :=
    transfer_checked_on_mainnet sys m (fourRegion c source mint vault authority false false signers ix) cu stk fp
      x0 x2 x3 x4 x5 x6 x7 x8 x9 x10 L' F hc S.guard
  obtain ⟨d, hfin, P1, P2, P3⟩ :=
    Works.finish_plain amt (fourRegion c source mint vault authority false false signers ix) (by omega) n205 kSo
      kDo
  have hB : AgaveTxBounds c (fourMetas source mint vault authority false false) signers ix :=
    bounds_four c source mint vault authority false false signers ix hSM hSV hMV hSA hMA hVA facts.srcSize
      facts.mintSize facts.dstSize sizeA (by omega)
  refine ⟨hB, p, o, d, hp, he, hr, hv.trans (hspec.trans hfin), fun post hpost calls => ⟨?_, ?_⟩⟩
  · show EndAccepted c (fourMetas source mint vault authority false false) signers splTokenProgId post
    exact accepted_of_region c source mint vault authority false false signers
      (padOf (c.acctOrEmpty authority).data.size + 41816 + ix.size)
      (fourRegion c source mint vault authority false false signers ix) d (by omega) hSM hSV hMV hSA hMA hVA S
      facts.mintSize sizeA P3 post hpost calls
  · show Transferred c (commitIx c (fourMetas source mint vault authority false false) signers post) mint source
      vault authority amt
    have P := WorksFour.paid_of_region c source mint vault authority false false signers amt
      (padOf (c.acctOrEmpty authority).data.size + 41816 + ix.size)
      (fourRegion c source mint vault authority false false signers ix) d (by omega) hSM hSV hMV hSA hMA hVA S
      facts.mintSize sizeA facts.debit facts.credit P1 P2 P3 post hpost
    exact Works.transferred_of facts P.src P.debit P.dst P.credit

end Bytes.CalleeFour
