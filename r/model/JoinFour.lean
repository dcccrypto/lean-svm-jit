import Join

open LeanSvmJit.Sbpf Bytes Bytes.Token Bytes.TransferChecked Bytes.Rule Bytes.Join
open LeanSVM (ACC_MEM_LO SvmState)
open LeanSVM.Verify (ChainAcct Pubkey byteArrayRead byteArrayReadU32 byteArrayReadU64 byteArrayReadPubkey
  splTokenProgId TokenProgramRule Chain TxAccMeta metaIsWritable findKeyIdx txAccSpecsAux txAccSpecs serializeTx
  SerializedAccSpec accOffsetNat totalAccsBytes accPtr afterAccsPtr ValidAccSlot ValidSerializedInput
  serializeTx_valid_input serializeTx_data_byte serializeTx_ix_byte readByteArray byteArrayRead_readByteArray
  readChainAcctFromSlot commitIxAcctsGo commitIx readPubkey)

namespace Bytes.JoinFour

set_option maxRecDepth 65536

def fourMetas (kS kM kD kA : Pubkey) (wM wA : Bool) : List TxAccMeta :=
  [⟨kS, true⟩, ⟨kM, wM⟩, ⟨kD, true⟩, ⟨kA, wA⟩]

def fourSpecs (c : Chain) (kS kM kD kA : Pubkey) (wM wA : Bool) (signers : List Pubkey) : List SerializedAccSpec :=
  [full c (fourMetas kS kM kD kA wM wA) signers kS, full c (fourMetas kS kM kD kA wM wA) signers kM,
    full c (fourMetas kS kM kD kA wM wA) signers kD, full c (fourMetas kS kM kD kA wM wA) signers kA]

theorem four_specs (c : Chain) (kS kM kD kA : Pubkey) (wM wA : Bool) (signers : List Pubkey)
    (hSM : kS ≠ kM) (hSD : kS ≠ kD) (hMD : kM ≠ kD) (hSA : kS ≠ kA) (hMA : kM ≠ kA) (hDA : kD ≠ kA) :
    txAccSpecs c (fourMetas kS kM kD kA wM wA) signers = fourSpecs c kS kM kD kA wM wA signers :=
  (aux_new c (fourMetas kS kM kD kA wM wA) signers [] ⟨kS, true⟩ [⟨kM, wM⟩, ⟨kD, true⟩, ⟨kA, wA⟩]
      (find_nil kS)).trans
    (congrArg (List.cons (full c (fourMetas kS kM kD kA wM wA) signers kS))
      ((aux_new c (fourMetas kS kM kD kA wM wA) signers [kS] ⟨kM, wM⟩ [⟨kD, true⟩, ⟨kA, wA⟩]
          (find_ne hSM (find_nil kM))).trans
        (congrArg (List.cons (full c (fourMetas kS kM kD kA wM wA) signers kM))
          ((aux_new c (fourMetas kS kM kD kA wM wA) signers [kM, kS] ⟨kD, true⟩ [⟨kA, wA⟩]
              (find_ne hSD (find_ne hMD (find_nil kD)))).trans
            (congrArg (List.cons (full c (fourMetas kS kM kD kA wM wA) signers kD))
              (aux_new c (fourMetas kS kM kD kA wM wA) signers [kD, kM, kS] ⟨kA, wA⟩ []
                (find_ne hSA (find_ne hMA (find_ne hDA (find_nil kA))))))))))

def padOf (n : Nat) : Nat := (n + 7) / 8 * 8

theorem ofNat_toNat (n : Nat) (h : n < 2 ^ 64) : (UInt64.ofNat n).toNat = n := by
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt h]

theorem stride_any (c : Chain) (all : List TxAccMeta) (signers : List Pubkey) (k : Pubkey)
    (hb : (c.acctOrEmpty k).data.size ≤ 10485760) :
    (full c all signers k).stride.toNat = padOf (c.acctOrEmpty k).data.size + 10336 := by
  have hs := stride_full c all signers k (c.acctOrEmpty k).data.size
    ((UInt64.ofNat (c.acctOrEmpty k).data.size + LeanSVM.ABI.accStrideRoundAdd) &&& LeanSVM.ABI.align8Mask) rfl rfl
  have e1 : (UInt64.ofNat (c.acctOrEmpty k).data.size).toNat = (c.acctOrEmpty k).data.size :=
    ofNat_toNat _ (by omega)
  have e2 : (LeanSVM.ABI.accStrideRoundAdd).toNat = 10343 := rfl
  have e3 : (UInt64.ofNat (c.acctOrEmpty k).data.size + LeanSVM.ABI.accStrideRoundAdd).toNat =
      (c.acctOrEmpty k).data.size + 10343 := by
    rw [add_toNat (UInt64.ofNat (c.acctOrEmpty k).data.size) LeanSVM.ABI.accStrideRoundAdd
      (by rw [e1, e2]; omega), e1, e2]
  rw [hs, LeanSVM.Verify.align8Mask_toNat, e3]
  unfold padOf
  omega

theorem pad_eq {inp : ByteArray} {n : Nat} (h : rd .b8 inp 31520 = UInt64.ofNat n) (hb : n ≤ 10485760) :
    ((rd .b8 inp 31520 + 7) &&& 0xfffffffffffffff8).toNat = padOf n := by
  have e1 : (UInt64.ofNat n).toNat = n := ofNat_toNat n (by omega)
  have e2 : (7 : UInt64).toNat = 7 := rfl
  have e3 : (UInt64.ofNat n + 7).toNat = n + 7 := by
    rw [add_toNat (UInt64.ofNat n) 7 (by rw [e1, e2]; omega), e1, e2]
  have e4 : ((UInt64.ofNat n + 7) &&& LeanSVM.ABI.align8Mask).toNat = (UInt64.ofNat n + 7).toNat / 8 * 8 :=
    LeanSVM.Verify.align8Mask_toNat _
  rw [h]
  show ((UInt64.ofNat n + 7) &&& LeanSVM.ABI.align8Mask).toNat = padOf n
  rw [e4, e3] <;> rfl

theorem adr_to (off j m : Nat) (h : off + j = m) :
    ACC_MEM_LO + UInt64.ofNat off + UInt64.ofNat j = ACC_MEM_LO + UInt64.ofNat m := by
  rw [adr, h]

theorem adr_to2 (off i j m : Nat) (h : off + i + j = m) :
    ACC_MEM_LO + UInt64.ofNat off + UInt64.ofNat i + UInt64.ofNat j = ACC_MEM_LO + UInt64.ofNat m := by
  rw [adr, adr, h]

theorem forall_four {P : TxAccMeta → Prop} {m1 m2 m3 m4 : TxAccMeta} (h1 : P m1) (h2 : P m2) (h3 : P m3)
    (h4 : P m4) : ∀ m ∈ [m1, m2, m3, m4], P m := by
  intro m hm
  rcases List.mem_cons.mp hm with rfl | hm
  · exact h1
  rcases List.mem_cons.mp hm with rfl | hm
  · exact h2
  rcases List.mem_cons.mp hm with rfl | hm
  · exact h3
  rcases List.mem_cons.mp hm with rfl | hm
  · exact h4
  · cases hm

theorem writable_src (kS kM kD kA : Pubkey) (wM wA : Bool) :
    metaIsWritable (fourMetas kS kM kD kA wM wA) kS = true := by
  show ((kS == kS && true) || _) = true
  rw [beq_self_eq_true] <;> rfl

theorem writable_mint (kS kM kD kA : Pubkey) (wM wA : Bool) (hSM : kS ≠ kM) (hMD : kM ≠ kD) (hMA : kM ≠ kA) :
    metaIsWritable (fourMetas kS kM kD kA wM wA) kM = wM := by
  show ((kS == kM && true) || ((kM == kM && wM) || ((kD == kM && true) || ((kA == kM && wA) || false)))) = wM
  rw [beq_false_of_ne hSM, beq_false_of_ne (Ne.symm hMD), beq_false_of_ne (Ne.symm hMA), beq_self_eq_true] <;>
    (cases wM <;> rfl)

theorem writable_dst (kS kM kD kA : Pubkey) (wM wA : Bool) (hSD : kS ≠ kD) (hMD : kM ≠ kD) :
    metaIsWritable (fourMetas kS kM kD kA wM wA) kD = true := by
  show ((kS == kD && true) || ((kM == kD && wM) || ((kD == kD && true) || ((kA == kD && wA) || false)))) = true
  rw [beq_false_of_ne hSD, beq_false_of_ne hMD, beq_self_eq_true] <;> rfl

theorem writable_auth (kS kM kD kA : Pubkey) (wM wA : Bool) (hSA : kS ≠ kA) (hMA : kM ≠ kA) (hDA : kD ≠ kA) :
    metaIsWritable (fourMetas kS kM kD kA wM wA) kA = wA := by
  show ((kS == kA && true) || ((kM == kA && wM) || ((kD == kA && true) || ((kA == kA && wA) || false)))) = wA
  rw [beq_false_of_ne hSA, beq_false_of_ne hMA, beq_false_of_ne hDA, beq_self_eq_true] <;> (cases wA <;> rfl)

theorem commit_four (c : Chain) (kS kM kD kA : Pubkey) (wM wA : Bool) (signers : List Pubkey) (sPost : SvmState)
    (hSM : kS ≠ kM) (hSD : kS ≠ kD) (hMD : kM ≠ kD) (hSA : kS ≠ kA) (hMA : kM ≠ kA) (hDA : kD ≠ kA)
    (sizeS : (c.acctOrEmpty kS).data.size = 165) (sizeM : (c.acctOrEmpty kM).data.size = 82)
    (sizeD : (c.acctOrEmpty kD).data.size = 165) :
    ∃ eS eM eD eA : Bool, ∀ k, (commitIx c (fourMetas kS kM kD kA wM wA) signers sPost).accts k =
      if wA && k == kA then some (readChainAcctFromSlot sPost kA (ACC_MEM_LO + UInt64.ofNat 31440) eA)
      else if k == kD then some (readChainAcctFromSlot sPost kD (ACC_MEM_LO + UInt64.ofNat 20936) eD)
      else if wM && k == kM then some (readChainAcctFromSlot sPost kM (ACC_MEM_LO + UInt64.ofNat 10512) eM)
      else if k == kS then some (readChainAcctFromSlot sPost kS (ACC_MEM_LO + UInt64.ofNat 8) eS)
      else c.accts k := by
  refine ⟨(full c (fourMetas kS kM kD kA wM wA) signers kS).isExecutable != 0,
    (full c (fourMetas kS kM kD kA wM wA) signers kM).isExecutable != 0,
    (full c (fourMetas kS kM kD kA wM wA) signers kD).isExecutable != 0,
    (full c (fourMetas kS kM kD kA wM wA) signers kA).isExecutable != 0, fun k => ?_⟩
  have sS := stride_full c (fourMetas kS kM kD kA wM wA) signers kS 165 10504 sizeS (by decide)
  have sM := stride_full c (fourMetas kS kM kD kA wM wA) signers kM 82 10424 sizeM (by decide)
  have sD := stride_full c (fourMetas kS kM kD kA wM wA) signers kD 165 10504 sizeD (by decide)
  have o1 : accOffsetNat (fourSpecs c kS kM kD kA wM wA signers) 1 = 10504 := by
    show (full c (fourMetas kS kM kD kA wM wA) signers kS).stride.toNat + 0 = 10504
    rw [sS] <;> rfl
  have o2 : accOffsetNat (fourSpecs c kS kM kD kA wM wA signers) 2 = 20928 := by
    show (full c (fourMetas kS kM kD kA wM wA) signers kS).stride.toNat +
      ((full c (fourMetas kS kM kD kA wM wA) signers kM).stride.toNat + 0) = 20928
    rw [sS, sM] <;> rfl
  have o3 : accOffsetNat (fourSpecs c kS kM kD kA wM wA signers) 3 = 31432 := by
    show (full c (fourMetas kS kM kD kA wM wA) signers kS).stride.toNat +
      ((full c (fourMetas kS kM kD kA wM wA) signers kM).stride.toNat +
        ((full c (fourMetas kS kM kD kA wM wA) signers kD).stride.toNat + 0)) = 31432
    rw [sS, sM, sD] <;> rfl
  have p0 : accPtr ACC_MEM_LO (fourSpecs c kS kM kD kA wM wA signers) 0 = ACC_MEM_LO + UInt64.ofNat 8 :=
    ptr_at (n := 0) rfl (by decide)
  have p1 : accPtr ACC_MEM_LO (fourSpecs c kS kM kD kA wM wA signers) 1 = ACC_MEM_LO + UInt64.ofNat 10512 :=
    ptr_at o1 (by decide)
  have p2 : accPtr ACC_MEM_LO (fourSpecs c kS kM kD kA wM wA signers) 2 = ACC_MEM_LO + UInt64.ofNat 20936 :=
    ptr_at o2 (by decide)
  have p3 : accPtr ACC_MEM_LO (fourSpecs c kS kM kD kA wM wA signers) 3 = ACC_MEM_LO + UInt64.ofNat 31440 :=
    ptr_at o3 (by decide)
  have hw0 : (metaIsWritable (fourMetas kS kM kD kA wM wA) kS && !false) = true := by
    rw [writable_src] <;> rfl
  have hw1 : (metaIsWritable (fourMetas kS kM kD kA wM wA) kM && !false) = wM := by
    rw [writable_mint kS kM kD kA wM wA hSM hMD hMA] <;> (cases wM <;> rfl)
  have hw2 : (metaIsWritable (fourMetas kS kM kD kA wM wA) kD && !false) = true := by
    rw [writable_dst kS kM kD kA wM wA hSD hMD] <;> rfl
  have hw3 : (metaIsWritable (fourMetas kS kM kD kA wM wA) kA && !false) = wA := by
    rw [writable_auth kS kM kD kA wM wA hSA hMA hDA] <;> (cases wA <;> rfl)
  have e0 := go_all (fourMetas kS kM kD kA wM wA) (fourSpecs c kS kM kD kA wM wA signers) sPost ⟨kS, true⟩
    ⟨kM, wM⟩ ⟨kD, true⟩ ⟨kA, wA⟩ (full c (fourMetas kS kM kD kA wM wA) signers kS)
    (full c (fourMetas kS kM kD kA wM wA) signers kM) (full c (fourMetas kS kM kD kA wM wA) signers kD)
    (full c (fourMetas kS kM kD kA wM wA) signers kA) c.accts true wM true wA hw0 hw1 hw2 hw3
  rw [p0, p1, p2, p3] at e0
  show commitIxAcctsGo (fourMetas kS kM kD kA wM wA) (txAccSpecs c (fourMetas kS kM kD kA wM wA) signers) sPost 0
    (fourMetas kS kM kD kA wM wA) (txAccSpecs c (fourMetas kS kM kD kA wM wA) signers) c.accts k = _
  rw [four_specs c kS kM kD kA wM wA signers hSM hSD hMD hSA hMA hDA]
  first
    | exact congrFun e0 k
    | (have e1 := congrFun e0 k
       simp only [Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte] at e1
       exact e1)

def fourRegion (c : Chain) (kS kM kD kA : Pubkey) (wM wA : Bool) (signers : List Pubkey) (ix : ByteArray) : ByteArray :=
  region (serializeTx c (fourMetas kS kM kD kA wM wA) signers ix splTokenProgId)
    (padOf (c.acctOrEmpty kA).data.size + 41816 + ix.size)

structure Serialized (c : Chain) (kS kM kD kA : Pubkey) (signers : List Pubkey) (inp : ByteArray) : Prop where
  guard : Guard inp
  src : At inp 48 80 96 (c.acctOrEmpty kS)
  dst : At inp 20976 21008 21024 (c.acctOrEmpty kD)
  signed : rd .b1 inp 31441 ≠ 0 → pk inp 31448 ∈ signers
  authOwner : (c.acctOrEmpty (pk inp 31448)).owner = pk inp 31480
  authSize : (c.acctOrEmpty (pk inp 31448)).data.size = (rd .b8 inp 31520).toNat
  lenS : rd .b8 inp 88 = 165
  lenD : rd .b8 inp 21016 = 165
  mint : Slot inp 10512 (c.acctOrEmpty kM)
  auth : Slot inp 31440 (c.acctOrEmpty kA)

structure SerializedIx (c : Chain) (kM kA : Pubkey) (signers : List Pubkey) (ix inp : ByteArray) : Prop where
  signer : inp.get! 31441 = if signers.contains kA then 1 else 0
  authKey : pk inp 31448 = kA
  mintKey : pk inp 10520 = kM
  padEq : (pad inp).toNat = padOf (c.acctOrEmpty kA).data.size
  ixByte : ∀ i, i < ix.size →
    byteArrayRead ix i = inp.get! (padOf (c.acctOrEmpty kA).data.size + 41784 + i)

theorem serialized_four_both (c : Chain) (kS kM kD kA : Pubkey) (wM wA : Bool) (signers : List Pubkey)
    (ix : ByteArray)
    (hSM : kS ≠ kM) (hSD : kS ≠ kD) (hMD : kM ≠ kD) (hSA : kS ≠ kA) (hMA : kM ≠ kA) (hDA : kD ≠ kA)
    (sizeS : (c.acctOrEmpty kS).data.size = 165) (sizeM : (c.acctOrEmpty kM).data.size = 82)
    (sizeD : (c.acctOrEmpty kD).data.size = 165) (sizeA : (c.acctOrEmpty kA).data.size ≤ 10485760)
    (ix10 : 10 ≤ ix.size) (ixSmall : ix.size < 2 ^ 32) (tag : byteArrayRead ix 0 = 12) :
    Serialized c kS kM kD kA signers (fourRegion c kS kM kD kA wM wA signers ix) ∧
      SerializedIx c kM kA signers ix (fourRegion c kS kM kD kA wM wA signers ix) := by
  have hspecs := four_specs c kS kM kD kA wM wA signers hSM hSD hMD hSA hMA hDA
  have hPle : padOf (c.acctOrEmpty kA).data.size ≤ (c.acctOrEmpty kA).data.size + 7 := by
    unfold padOf
    omega
  have hPge : (c.acctOrEmpty kA).data.size ≤ padOf (c.acctOrEmpty kA).data.size := by
    unfold padOf
    omega
  have sS := stride_full c (fourMetas kS kM kD kA wM wA) signers kS 165 10504 sizeS (by decide)
  have sM := stride_full c (fourMetas kS kM kD kA wM wA) signers kM 82 10424 sizeM (by decide)
  have sD := stride_full c (fourMetas kS kM kD kA wM wA) signers kD 165 10504 sizeD (by decide)
  have sA := stride_any c (fourMetas kS kM kD kA wM wA) signers kA sizeA
  have w1 : (10504 : UInt64).toNat = 10504 := rfl
  have w2 : (10424 : UInt64).toNat = 10424 := rfl
  have o1 : accOffsetNat (fourSpecs c kS kM kD kA wM wA signers) 1 = 10504 := by
    show (full c (fourMetas kS kM kD kA wM wA) signers kS).stride.toNat + 0 = 10504
    rw [sS] <;> rfl
  have o2 : accOffsetNat (fourSpecs c kS kM kD kA wM wA signers) 2 = 20928 := by
    show (full c (fourMetas kS kM kD kA wM wA) signers kS).stride.toNat +
      ((full c (fourMetas kS kM kD kA wM wA) signers kM).stride.toNat + 0) = 20928
    rw [sS, sM] <;> rfl
  have o3 : accOffsetNat (fourSpecs c kS kM kD kA wM wA signers) 3 = 31432 := by
    show (full c (fourMetas kS kM kD kA wM wA) signers kS).stride.toNat +
      ((full c (fourMetas kS kM kD kA wM wA) signers kM).stride.toNat +
        ((full c (fourMetas kS kM kD kA wM wA) signers kD).stride.toNat + 0)) = 31432
    rw [sS, sM, sD] <;> rfl
  have o4 : accOffsetNat (fourSpecs c kS kM kD kA wM wA signers) 4 =
      padOf (c.acctOrEmpty kA).data.size + 41768 := by
    show (full c (fourMetas kS kM kD kA wM wA) signers kS).stride.toNat +
      ((full c (fourMetas kS kM kD kA wM wA) signers kM).stride.toNat +
        ((full c (fourMetas kS kM kD kA wM wA) signers kD).stride.toNat +
          ((full c (fourMetas kS kM kD kA wM wA) signers kA).stride.toNat + 0))) =
      padOf (c.acctOrEmpty kA).data.size + 41768
    rw [sS, sM, sD, sA, w1, w2]
    omega
  have p0 : accPtr ACC_MEM_LO (fourSpecs c kS kM kD kA wM wA signers) 0 = ACC_MEM_LO + UInt64.ofNat 8 :=
    ptr_at (n := 0) rfl (by decide)
  have p1 : accPtr ACC_MEM_LO (fourSpecs c kS kM kD kA wM wA signers) 1 = ACC_MEM_LO + UInt64.ofNat 10512 :=
    ptr_at o1 (by decide)
  have p2 : accPtr ACC_MEM_LO (fourSpecs c kS kM kD kA wM wA signers) 2 = ACC_MEM_LO + UInt64.ofNat 20936 :=
    ptr_at o2 (by decide)
  have p3 : accPtr ACC_MEM_LO (fourSpecs c kS kM kD kA wM wA signers) 3 = ACC_MEM_LO + UInt64.ofNat 31440 :=
    ptr_at o3 (by decide)
  have p4 : afterAccsPtr ACC_MEM_LO (fourSpecs c kS kM kD kA wM wA signers) =
      ACC_MEM_LO + UInt64.ofNat (padOf (c.acctOrEmpty kA).data.size + 41776) := by
    show accPtr ACC_MEM_LO (fourSpecs c kS kM kD kA wM wA signers) 4 = _
    exact ptr_at o4 (adr_to 8 (padOf (c.acctOrEmpty kA).data.size + 41768)
      (padOf (c.acctOrEmpty kA).data.size + 41776) (by omega))
  have hTot : totalAccsBytes (fourSpecs c kS kM kD kA wM wA signers) = padOf (c.acctOrEmpty kA).data.size + 41768 := o4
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
  have V := serializeTx_valid_input c (fourMetas kS kM kD kA wM wA) signers ix splTokenProgId
    (show 4 ≤ 255 from by omega) hDS hNW
  rw [hspecs] at V
  have hdS : ∀ i, i < 165 → (serializeTx c (fourMetas kS kM kD kA wM wA) signers ix splTokenProgId).mem
      (ACC_MEM_LO + UInt64.ofNat (8 + 88 + i)) = byteArrayRead (c.acctOrEmpty kS).data i := by
    intro i hi
    have h := serializeTx_data_byte c (fourMetas kS kM kD kA wM wA) signers ix splTokenProgId hDS hNW (k := 0)
      (show 0 < 4 from by omega) (nondup_of hspecs 0 _ (show 0 < 4 from by omega) rfl) (i := i)
      (show i < (c.acctOrEmpty kS).data.size from by omega)
    rw [hspecs, p0, data_adr 8 i] at h
    exact h
  have hdD : ∀ i, i < 165 → (serializeTx c (fourMetas kS kM kD kA wM wA) signers ix splTokenProgId).mem
      (ACC_MEM_LO + UInt64.ofNat (20936 + 88 + i)) = byteArrayRead (c.acctOrEmpty kD).data i := by
    intro i hi
    have h := serializeTx_data_byte c (fourMetas kS kM kD kA wM wA) signers ix splTokenProgId hDS hNW (k := 2)
      (show 2 < 4 from by omega) (nondup_of hspecs 2 _ (show 2 < 4 from by omega) rfl) (i := i)
      (show i < (c.acctOrEmpty kD).data.size from by omega)
    rw [hspecs, p2, data_adr 20936 i] at h
    exact h
  have hdM : ∀ i, i < (c.acctOrEmpty kM).data.size →
      (serializeTx c (fourMetas kS kM kD kA wM wA) signers ix splTokenProgId).mem
        (ACC_MEM_LO + UInt64.ofNat (10512 + 88 + i)) = byteArrayRead (c.acctOrEmpty kM).data i := by
    intro i hi
    have h := serializeTx_data_byte c (fourMetas kS kM kD kA wM wA) signers ix splTokenProgId hDS hNW (k := 1)
      (show 1 < 4 from by omega) (nondup_of hspecs 1 _ (show 1 < 4 from by omega) rfl) (i := i)
      (show i < (c.acctOrEmpty kM).data.size from hi)
    rw [hspecs, p1, data_adr 10512 i] at h
    exact h
  have hdA : ∀ i, i < (c.acctOrEmpty kA).data.size →
      (serializeTx c (fourMetas kS kM kD kA wM wA) signers ix splTokenProgId).mem
        (ACC_MEM_LO + UInt64.ofNat (31440 + 88 + i)) = byteArrayRead (c.acctOrEmpty kA).data i := by
    intro i hi
    have h := serializeTx_data_byte c (fourMetas kS kM kD kA wM wA) signers ix splTokenProgId hDS hNW (k := 3)
      (show 3 < 4 from by omega) (nondup_of hspecs 3 _ (show 3 < 4 from by omega) rfl) (i := i)
      (show i < (c.acctOrEmpty kA).data.size from hi)
    rw [hspecs, p3, data_adr 31440 i] at h
    exact h
  have hix : (serializeTx c (fourMetas kS kM kD kA wM wA) signers ix splTokenProgId).mem
      (ACC_MEM_LO + UInt64.ofNat (padOf (c.acctOrEmpty kA).data.size + 41784)) = 12 := by
    have h := serializeTx_ix_byte c (fourMetas kS kM kD kA wM wA) signers ix splTokenProgId hNW (i := 0)
      (show 0 < ix.size from by omega)
    have e : ACC_MEM_LO + UInt64.ofNat (padOf (c.acctOrEmpty kA).data.size + 41776) + 8 + UInt64.ofNat 0 =
        ACC_MEM_LO + UInt64.ofNat (padOf (c.acctOrEmpty kA).data.size + 41784) :=
      adr_to2 (padOf (c.acctOrEmpty kA).data.size + 41776) 8 0 (padOf (c.acctOrEmpty kA).data.size + 41784)
        (by omega)
    rw [hspecs, p4, e, tag] at h
    exact h
  have hixs : ∀ i, i < ix.size → (serializeTx c (fourMetas kS kM kD kA wM wA) signers ix splTokenProgId).mem
      (ACC_MEM_LO + UInt64.ofNat (padOf (c.acctOrEmpty kA).data.size + 41784 + i)) = byteArrayRead ix i := by
    intro i hi
    have h := serializeTx_ix_byte c (fourMetas kS kM kD kA wM wA) signers ix splTokenProgId hNW (i := i) hi
    have e : ACC_MEM_LO + UInt64.ofNat (padOf (c.acctOrEmpty kA).data.size + 41776) + 8 + UInt64.ofNat i =
        ACC_MEM_LO + UInt64.ofNat (padOf (c.acctOrEmpty kA).data.size + 41784 + i) :=
      adr_to2 (padOf (c.acctOrEmpty kA).data.size + 41776) 8 i (padOf (c.acctOrEmpty kA).data.size + 41784 + i)
        (by omega)
    rw [hspecs, p4, e] at h
    exact h
  have A : Agree (serializeTx c (fourMetas kS kM kD kA wM wA) signers ix splTokenProgId)
      (fourRegion c kS kM kD kA wM wA signers ix) (padOf (c.acctOrEmpty kA).data.size + 41816 + ix.size) :=
    region_agree _ _
  have hsz : (fourRegion c kS kM kD kA wM wA signers ix).size = padOf (c.acctOrEmpty kA).data.size + 41816 + ix.size :=
    region_size _ _
  generalize fourRegion c kS kM kD kA wM wA signers ix = inp at A hsz ⊢
  generalize serializeTx c (fourMetas kS kM kD kA wM wA) signers ix splTokenProgId = s at V hdS hdD hdM hdA hix hixs A

  have v0 := V.slotsValid 0 (show 0 < 4 from by omega)
  have v1 := V.slotsValid 1 (show 1 < 4 from by omega)
  have v2 := V.slotsValid 2 (show 2 < 4 from by omega)
  have v3 := V.slotsValid 3 (show 3 < 4 from by omega)
  rw [p0] at v0
  rw [p1] at v1
  rw [p2] at v2
  rw [p3] at v3
  obtain ⟨_, _, _, owS, lamS, lenS⟩ :=
    full_bytes (o := 8) (spec := full c (fourMetas kS kM kD kA wM wA) signers kS) A (by omega) v0 rfl
  obtain ⟨mM, _, kkM, owM, lamM, lenM⟩ :=
    full_bytes (o := 10512) (spec := full c (fourMetas kS kM kD kA wM wA) signers kM) A (by omega) v1 rfl
  have kkM' : pk inp 10520 = kM := kkM
  obtain ⟨mD, _, _, owD, lamD, lenD⟩ :=
    full_bytes (o := 20936) (spec := full c (fourMetas kS kM kD kA wM wA) signers kD) A (by omega) v2 rfl
  obtain ⟨mA, sgA, kkA, owA, lamA, lenA⟩ :=
    full_bytes (o := 31440) (spec := full c (fourMetas kS kM kD kA wM wA) signers kA) A (by omega) v3 rfl
  have sgA' : inp.get! 31441 = if signers.contains kA then 1 else 0 := sgA
  have kkA' : pk inp 31448 = kA := kkA
  have owA' : pk inp 31480 = (c.acctOrEmpty kA).owner := owA
  have lenA' : rd .b8 inp 31520 = UInt64.ofNat (c.acctOrEmpty kA).data.size := lenA
  have hP := pad_eq lenA' sizeA

  have z : ACC_MEM_LO + UInt64.ofNat 0 = ACC_MEM_LO := by decide
  have q1 : rd .b8 inp 0 = 4 := by
    have h := Agree.u64 A 0 (by omega)
    rw [z, V.numAccsEq] at h
    exact h.symm
  have q0 : rd .b1 inp 0 = 4 := low_byte inp 0 4 q1 (by decide)
  have q2 : rd .b8 inp 88 = 165 := by
    have h : rd .b8 inp 88 = UInt64.ofNat (c.acctOrEmpty kS).data.size := lenS
    rw [sizeS] at h
    exact h
  have q3 : rd .b1 inp 10512 = 255 := by
    show (inp.get! 10512).toUInt64 = 255
    rw [mM] <;> rfl
  have q4 : rd .b8 inp 10592 = 82 := by
    have h : rd .b8 inp 10592 = UInt64.ofNat (c.acctOrEmpty kM).data.size := lenM
    rw [sizeM] at h
    exact h
  have q5 : rd .b1 inp 20936 = 255 := by
    show (inp.get! 20936).toUInt64 = 255
    rw [mD] <;> rfl
  have q6 : rd .b8 inp 21016 = 165 := by
    have h : rd .b8 inp 21016 = UInt64.ofNat (c.acctOrEmpty kD).data.size := lenD
    rw [sizeD] at h
    exact h
  have q7 : rd .b1 inp 31440 = 255 := by
    show (inp.get! 31440).toUInt64 = 255
    rw [mA] <;> rfl
  have q8 : rd .b1 inp (padOf (c.acctOrEmpty kA).data.size + 41784) = 12 := by
    show (inp.get! (padOf (c.acctOrEmpty kA).data.size + 41784)).toUInt64 = 12
    rw [← A (padOf (c.acctOrEmpty kA).data.size + 41784) (by omega), hix] <;> rfl
  have q9 : evalJcc64 .lt (rd .b8 inp (padOf (c.acctOrEmpty kA).data.size + 41776)) 10 = false := by
    have h := Agree.u64 A (padOf (c.acctOrEmpty kA).data.size + 41776) (by omega)
    rw [← p4, V.ixLenEq] at h
    show decide (rd .b8 inp (padOf (c.acctOrEmpty kA).data.size + 41776) < 10) = false
    rw [← h]
    apply decide_eq_false
    intro hlt
    have h1 := UInt64.lt_iff_toNat_lt.mp hlt
    rw [ofNat_toNat ix.size (by omega)] at h1
    have h2 : (10 : UInt64).toNat = 10 := rfl
    omega
  have g226 : evalJcc64 .eq (rd .b1 inp 0) 3 = false := by
    show (rd .b1 inp 0 == 3) = false
    rw [q0] <;> rfl
  have g227 : evalJcc64 .ne (rd .b1 inp 0) 4 = false := by
    show (rd .b1 inp 0 != 4) = false
    rw [q0] <;> rfl
  have g229 : evalJcc64 .ne (rd .b8 inp 88) 165 = false := by
    show (rd .b8 inp 88 != 165) = false
    rw [q2] <;> rfl
  have g231 : evalJcc64 .ne (rd .b1 inp 10512) 255 = false := by
    show (rd .b1 inp 10512 != 255) = false
    rw [q3] <;> rfl
  have g233 : evalJcc64 .ne (rd .b8 inp 10592) 82 = false := by
    show (rd .b8 inp 10592 != 82) = false
    rw [q4] <;> rfl
  have g235 : evalJcc64 .ne (rd .b1 inp 20936) 255 = false := by
    show (rd .b1 inp 20936 != 255) = false
    rw [q5] <;> rfl
  have g237 : evalJcc64 .ne (rd .b8 inp 21016) 165 = false := by
    show (rd .b8 inp 21016 != 165) = false
    rw [q6] <;> rfl
  have g239 : evalJcc64 .ne (rd .b1 inp 31440) 255 = false := by
    show (rd .b1 inp 31440 != 255) = false
    rw [q7] <;> rfl
  have g253 : evalJcc64 .ne (rd .b1 inp (padOf (c.acctOrEmpty kA).data.size + 41784)) 12 = false := by
    show (rd .b1 inp (padOf (c.acctOrEmpty kA).data.size + 41784) != 12) = false
    rw [q8] <;> rfl
  have G : Guard inp :=
    ⟨by omega, by rw [hP]; omega, by rw [hP]; omega, g226, g227, g229, g231, g233, g235, g237, g239,
      by rw [hP]; exact q9, by rw [hP]; exact g253⟩

  have hAS : At inp 48 80 96 (c.acctOrEmpty kS) := at_pre (o := 8) A (by omega) owS lamS sizeS hdS
  have hAD : At inp 20976 21008 21024 (c.acctOrEmpty kD) := at_pre (o := 20936) A (by omega) owD lamD sizeD hdD
  have hM : Slot inp 10512 (c.acctOrEmpty kM) :=
    slot_pre (o := 10512) (a := c.acctOrEmpty kM) A (by omega) owM lamM lenM hdM
  have hA : Slot inp 31440 (c.acctOrEmpty kA) :=
    slot_pre (o := 31440) (a := c.acctOrEmpty kA) A (by omega) owA lamA lenA hdA
  refine ⟨⟨G, hAS, hAD, fun h9 => ?_, ?_, ?_, q2, q6, hM, hA⟩,
    ⟨sgA', kkA', kkM', hP, fun i hi =>
      (hixs i hi).symm.trans (A (padOf (c.acctOrEmpty kA).data.size + 41784 + i) (by omega))⟩⟩
  · rw [kkA']
    by_cases hc : signers.contains kA = true
    · exact List.contains_iff_mem.mp hc
    · exfalso
      apply h9
      show (inp.get! 31441).toUInt64 = 0
      rw [sgA', if_neg hc] <;> rfl
  · rw [kkA']
    exact owA'.symm
  · rw [kkA', lenA', ofNat_toNat _ (by omega)]

theorem serialized_four (c : Chain) (kS kM kD kA : Pubkey) (wM wA : Bool) (signers : List Pubkey) (ix : ByteArray)
    (hSM : kS ≠ kM) (hSD : kS ≠ kD) (hMD : kM ≠ kD) (hSA : kS ≠ kA) (hMA : kM ≠ kA) (hDA : kD ≠ kA)
    (sizeS : (c.acctOrEmpty kS).data.size = 165) (sizeM : (c.acctOrEmpty kM).data.size = 82)
    (sizeD : (c.acctOrEmpty kD).data.size = 165) (sizeA : (c.acctOrEmpty kA).data.size ≤ 10485760)
    (ix10 : 10 ≤ ix.size) (ixSmall : ix.size < 2 ^ 32) (tag : byteArrayRead ix 0 = 12) :
    Serialized c kS kM kD kA signers (fourRegion c kS kM kD kA wM wA signers ix) :=
  (serialized_four_both c kS kM kD kA wM wA signers ix hSM hSD hMD hSA hMA hDA sizeS sizeM sizeD sizeA ix10
    ixSmall tag).1

theorem four_accounts_join (sys : SyscallHandler) (m : GuestMem) (cu : Int64) (stk : ByteArray) (fp : Nat)
    (x0 x2 x3 x4 x5 x6 x7 x8 x9 x10 : UInt64)
    (c : Chain) (kS kM kD kA : Pubkey) (wM wA : Bool) (signers : List Pubkey) (ix : ByteArray) (rentMin : Nat)
    (hSM : kS ≠ kM) (hSD : kS ≠ kD) (hMD : kM ≠ kD) (hSA : kS ≠ kA) (hMA : kM ≠ kA) (hDA : kD ≠ kA)
    (sizeS : (c.acctOrEmpty kS).data.size = 165) (sizeM : (c.acctOrEmpty kM).data.size = 82)
    (sizeD : (c.acctOrEmpty kD).data.size = 165) (sizeA : (c.acctOrEmpty kA).data.size ≤ 10485760)
    (ix10 : 10 ≤ ix.size) (ixSmall : ix.size < 2 ^ 32) (tag : byteArrayRead ix 0 = 12)
    (I : ChainInvariant (c.acctOrEmpty kS) (c.acctOrEmpty kD))
    (L : Layout m (fourRegion c kS kM kD kA wM wA signers ix)) (F : Frame m stk x10 fp) (hc : (153 : Int) ≤ cu.toInt) :
    ∃ prog o, load elf = .ok prog ∧ prog.entryPc = 225 ∧
      Reaches prog sys (mkSt x0 0x400000000 x2 x3 x4 x5 x6 x7 x8 x9 x10 225 cu #[] m) o ∧
      view o = transferCheckedSpec (fourRegion c kS kM kD kA wM wA signers ix) ∧
      ((∃ code custom, view o = .err code custom) ∨
        (∃ d, view o = .ok 0 d ∧ ∀ sPost : SvmState,
          (∀ i, i < padOf (c.acctOrEmpty kA).data.size + 41816 + ix.size →
            sPost.mem (ACC_MEM_LO + UInt64.ofNat i) = d.get! i) →
          ∀ k, TokenProgramRule c.acctOrEmpty rentMin signers (c.acctOrEmpty k)
            ((commitIx c (fourMetas kS kM kD kA wM wA) signers sPost).accts k))) := by
  have S := serialized_four c kS kM kD kA wM wA signers ix hSM hSD hMD hSA hMA hDA sizeS sizeM sizeD sizeA ix10
    ixSmall tag
  have hsz : (fourRegion c kS kM kD kA wM wA signers ix).size = padOf (c.acctOrEmpty kA).data.size + 41816 + ix.size :=
    region_size _ _
  obtain ⟨p, o, hp, he, hr, hv, h⟩ :=
    token_rule_on_mainnet_of_invariant sys m (fourRegion c kS kM kD kA wM wA signers ix) cu stk fp
      x0 x2 x3 x4 x5 x6 x7 x8 x9 x10 L F hc S.guard c.acctOrEmpty rentMin signers (c.acctOrEmpty kS)
      (c.acctOrEmpty kD) S.src S.dst S.signed S.authOwner S.authSize (invariant_of_chain S.src S.dst I)
  refine ⟨p, o, hp, he, hr, hv, ?_⟩
  rcases h with h | ⟨d, hd, h⟩
  · exact .inl h
  · refine .inr ⟨d, hd, fun sPost hpost k => ?_⟩
    have hspec : transferCheckedSpec (fourRegion c kS kM kD kA wM wA signers ix) = .ok 0 d := hv.symm.trans hd
    have Fx := facts_of_fin (by omega) (fin_of_ok hspec).2
    have lS : rd .b8 d 88 = 165 :=
      (r64_congr d _ 88 (fun i h1 h2 =>
        Fx.get i (by omega) (by omega) (by omega) (by omega) (by omega))).trans S.lenS
    have lD : rd .b8 d 21016 = 165 :=
      (r64_congr d _ 21016 (fun i h1 h2 =>
        Fx.get i (by omega) (by omega) (by omega) (by omega) (by omega))).trans S.lenD
    have hPge : (c.acctOrEmpty kA).data.size ≤ padOf (c.acctOrEmpty kA).data.size := by
      unfold padOf
      omega
    obtain ⟨eS, eM, eD, eA, hcommit⟩ :=
      commit_four c kS kM kD kA wM wA signers sPost hSM hSD hMD hSA hMA hDA sizeS sizeM sizeD
    have hBS : At d 48 80 96 (readChainAcctFromSlot sPost kS (ACC_MEM_LO + UInt64.ofNat 8) eS) :=
      at_post (o := 8) hpost (by omega) lS kS eS
    have hBD : At d 20976 21008 21024 (readChainAcctFromSlot sPost kD (ACC_MEM_LO + UInt64.ofNat 20936) eD) :=
      at_post (o := 20936) hpost (by omega) lD kD eD
    obtain ⟨rS, rD⟩ := h _ _ hBS hBD
    rw [hcommit k]
    by_cases e4 : (wA && k == kA) = true
    · rw [if_pos e4]
      have e4' : wA = true ∧ (k == kA) = true := by
        rw [Bool.and_eq_true] at e4
        exact e4
      rw [eq_of_beq e4'.2]
      exact slot_same hpost S.auth (by omega) (by omega)
        (fun i h1 h2 => Fx.get i (by omega) (by omega) (by omega) (by omega) (by omega)) kA eA
        c.acctOrEmpty rentMin signers
    · rw [if_neg e4]
      by_cases e2 : k = kD
      · rw [e2, if_pos (beq_self_eq_true kD)]
        exact rD
      · rw [if_neg (show ¬ ((k == kD) = true) from fun e => e2 (eq_of_beq e))]
        by_cases e3 : (wM && k == kM) = true
        · rw [if_pos e3]
          have e3' : wM = true ∧ (k == kM) = true := by
            rw [Bool.and_eq_true] at e3
            exact e3
          rw [eq_of_beq e3'.2]
          exact slot_same hpost S.mint (by omega) (by omega)
            (fun i h1 h2 => Fx.get i (by omega) (by omega) (by omega) (by omega) (by omega)) kM eM
            c.acctOrEmpty rentMin signers
        · rw [if_neg e3]
          by_cases e1 : k = kS
          · rw [e1, if_pos (beq_self_eq_true kS)]
            exact rS
          · rw [if_neg (show ¬ ((k == kS) = true) from fun e => e1 (eq_of_beq e))]
            cases hk : c.accts k with
            | some a =>
              rw [acctOrEmpty_some hk]
              exact LeanSVM.Verify.TokenProgramRule.same_data rfl (Nat.le_refl _) rfl
            | none => exact rule_absent _ _ _ _ (acctOrEmpty_none_data hk)

end Bytes.JoinFour
