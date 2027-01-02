import RuleSelf

open LeanSvmJit.Sbpf Bytes Bytes.Token Bytes.Move Bytes.TransferCheckedSelf Bytes.Rule
open LeanSVM (ACC_MEM_LO SvmState)
open LeanSVM.Verify (ChainAcct Pubkey byteArrayRead byteArrayReadU32 byteArrayReadU64 byteArrayReadPubkey
  splTokenProgId TokenProgramRule Chain TxAccMeta metaIsWritable findKeyIdx txAccSpecsAux txAccSpecs serializeTx
  SerializedAccSpec accOffsetNat totalAccsBytes accPtr afterAccsPtr ValidAccSlot ValidSerializedInput
  serializeTx_valid_input serializeTx_data_byte serializeTx_ix_byte readByteArray byteArrayRead_readByteArray
  readChainAcctFromSlot commitIxAcctsGo commitIx readPubkey)

namespace Bytes.Join

set_option maxRecDepth 65536

theorem byteArrayRead_get! (b : ByteArray) (i : Nat) : byteArrayRead b i = b.get! i := by
  cases b with
  | mk bs =>
    unfold byteArrayRead
    by_cases h : i < bs.size
    · have h' : i < (ByteArray.mk bs).size := h
      rw [dif_pos h']
      show bs[i] = bs[i]!
      exact (getElem!_pos bs i h).symm
    · have h' : ¬ i < (ByteArray.mk bs).size := h
      rw [dif_neg h']
      show (0 : UInt8) = bs[i]!
      exact (getElem!_neg bs i h).symm

@[reducible] def Agree (s : SvmState) (b : ByteArray) (n : Nat) : Prop :=
  ∀ i, i < n → s.mem (ACC_MEM_LO + UInt64.ofNat i) = b.get! i

def region (s : SvmState) (n : Nat) : ByteArray := readByteArray s ACC_MEM_LO n

theorem region_size (s : SvmState) (n : Nat) : (region s n).size = n := by
  simp [region, readByteArray, ByteArray.size]

theorem region_agree (s : SvmState) (n : Nat) : Agree s (region s n) n := fun i hi =>
  ((byteArrayRead_get! (region s n) i).symm.trans (byteArrayRead_readByteArray s ACC_MEM_LO n i hi)).symm

theorem adr (off j : Nat) :
    ACC_MEM_LO + UInt64.ofNat off + UInt64.ofNat j = ACC_MEM_LO + UInt64.ofNat (off + j) := by
  rw [UInt64.ofNat_add, Bytes.u64_add_assoc]

theorem Agree.u32 {s : SvmState} {b : ByteArray} {n : Nat} (h : Agree s b n) (off : Nat) (ho : off + 4 ≤ n) :
    s.readU32 (ACC_MEM_LO + UInt64.ofNat off) = readU32LE b off := by
  have e1 : ACC_MEM_LO + UInt64.ofNat off + 1 = ACC_MEM_LO + UInt64.ofNat (off + 1) := adr off 1
  have e2 : ACC_MEM_LO + UInt64.ofNat off + 2 = ACC_MEM_LO + UInt64.ofNat (off + 2) := adr off 2
  have e3 : ACC_MEM_LO + UInt64.ofNat off + 3 = ACC_MEM_LO + UInt64.ofNat (off + 3) := adr off 3
  show (s.mem (ACC_MEM_LO + UInt64.ofNat off)).toUInt32 |||
      ((s.mem (ACC_MEM_LO + UInt64.ofNat off + 1)).toUInt32 <<< 8) |||
      ((s.mem (ACC_MEM_LO + UInt64.ofNat off + 2)).toUInt32 <<< 16) |||
      ((s.mem (ACC_MEM_LO + UInt64.ofNat off + 3)).toUInt32 <<< 24) =
    (b.get! off).toUInt32 ||| ((b.get! (off + 1)).toUInt32 <<< 8) ||| ((b.get! (off + 2)).toUInt32 <<< 16) |||
      ((b.get! (off + 3)).toUInt32 <<< 24)
  rw [e1, e2, e3, h off (by omega), h (off + 1) (by omega), h (off + 2) (by omega), h (off + 3) (by omega)]

theorem Agree.u64 {s : SvmState} {b : ByteArray} {n : Nat} (h : Agree s b n) (off : Nat) (ho : off + 8 ≤ n) :
    s.readU64 (ACC_MEM_LO + UInt64.ofNat off) = rd .b8 b off := by
  have e4 : ACC_MEM_LO + UInt64.ofNat off + 4 = ACC_MEM_LO + UInt64.ofNat (off + 4) := adr off 4
  show (s.readU32 (ACC_MEM_LO + UInt64.ofNat off)).toUInt64 |||
      ((s.readU32 (ACC_MEM_LO + UInt64.ofNat off + 4)).toUInt64 <<< 32) =
    (readU32LE b off).toUInt64 ||| ((readU32LE b (off + 4)).toUInt64 <<< 32)
  rw [e4, Agree.u32 h off (by omega), Agree.u32 h (off + 4) (by omega)]

theorem Agree.pk {s : SvmState} {b : ByteArray} {n : Nat} (h : Agree s b n) (off : Nat) (ho : off + 32 ≤ n) :
    readPubkey s (ACC_MEM_LO + UInt64.ofNat off) = pk b off := by
  have e8 : ACC_MEM_LO + UInt64.ofNat off + 8 = ACC_MEM_LO + UInt64.ofNat (off + 8) := adr off 8
  have e16 : ACC_MEM_LO + UInt64.ofNat off + 16 = ACC_MEM_LO + UInt64.ofNat (off + 16) := adr off 16
  have e24 : ACC_MEM_LO + UInt64.ofNat off + 24 = ACC_MEM_LO + UInt64.ofNat (off + 24) := adr off 24
  show (⟨s.readU64 (ACC_MEM_LO + UInt64.ofNat off), s.readU64 (ACC_MEM_LO + UInt64.ofNat off + 8),
      s.readU64 (ACC_MEM_LO + UInt64.ofNat off + 16), s.readU64 (ACC_MEM_LO + UInt64.ofNat off + 24)⟩ : Pubkey) =
    ⟨rd .b8 b off, rd .b8 b (off + 8), rd .b8 b (off + 16), rd .b8 b (off + 24)⟩
  rw [e8, e16, e24, Agree.u64 h off (by omega), Agree.u64 h (off + 8) (by omega),
    Agree.u64 h (off + 16) (by omega), Agree.u64 h (off + 24) (by omega)]

theorem data_adr (o i : Nat) :
    LeanSVM.AccountView.dataPtr (ACC_MEM_LO + UInt64.ofNat o) + UInt64.ofNat i =
      ACC_MEM_LO + UInt64.ofNat (o + 88 + i) := by
  have e : LeanSVM.AccountView.dataPtr (ACC_MEM_LO + UInt64.ofNat o) = ACC_MEM_LO + UInt64.ofNat (o + 88) :=
    adr o 88
  rw [e]
  exact adr (o + 88) i

theorem low_byte (b : ByteArray) (off : Nat) (v : UInt64) (h : rd .b8 b off = v) (hv : v.toNat < 256) :
    rd .b1 b off = v := by
  apply UInt64.toNat_inj.mp
  have h' : (readU64LE b off).toNat = v.toNat := congrArg UInt64.toNat h
  unfold readU64LE readU32LE at h'
  rw [word8, word4, word4] at h'
  have h0 := (b.get! off).toNat_lt
  show (b.get! off).toUInt64.toNat = v.toNat
  rw [UInt8.toNat_toUInt64]
  omega

theorem byte_one (x : UInt8) (h : x.toUInt64 = 1) : x = 1 := by
  apply UInt8.toNat_inj.mp
  have h' := congrArg UInt64.toNat h
  rw [UInt8.toNat_toUInt64] at h'
  exact h'

def payMetas (kS kM kD : Pubkey) (wM wA : Bool) : List TxAccMeta :=
  [⟨kS, true⟩, ⟨kM, wM⟩, ⟨kD, true⟩, ⟨kS, wA⟩]

def full (c : Chain) (all : List TxAccMeta) (signers : List Pubkey) (k : Pubkey) : SerializedAccSpec :=
  { isDup := false
    dupIdx := LeanSVM.ABI.nonDupMarker
    isSigner := if signers.contains k then 1 else 0
    isWritable := if metaIsWritable all k then 1 else 0
    isExecutable := if (c.acctOrEmpty k).executable then 1 else 0
    key := k
    owner := (c.acctOrEmpty k).owner
    lamports := (c.acctOrEmpty k).lamports
    dataLen := UInt64.ofNat (c.acctOrEmpty k).data.size }

def paySpecs (c : Chain) (kS kM kD : Pubkey) (wM wA : Bool) (signers : List Pubkey) : List SerializedAccSpec :=
  [full c (payMetas kS kM kD wM wA) signers kS, full c (payMetas kS kM kD wM wA) signers kM,
    full c (payMetas kS kM kD wM wA) signers kD, { isDup := true, dupIdx := UInt8.ofNat 0 }]

theorem find_nil (k : Pubkey) : findKeyIdx k [] = none := rfl

theorem find_ne {k x : Pubkey} {xs : List Pubkey} (h : x ≠ k) (r : findKeyIdx k xs = none) :
    findKeyIdx k (x :: xs) = none := by
  show (if x == k then some 0 else (findKeyIdx k xs).map (· + 1)) = none
  rw [if_neg (show ¬ ((x == k) = true) from fun e => h (eq_of_beq e)), r] <;> rfl

theorem find_hit (k : Pubkey) (xs : List Pubkey) : findKeyIdx k (k :: xs) = some 0 := by
  show (if k == k then some 0 else (findKeyIdx k xs).map (· + 1)) = some 0
  rw [if_pos (beq_self_eq_true k)]

theorem aux_cons (c : Chain) (all : List TxAccMeta) (signers seenRev : List Pubkey) (m : TxAccMeta)
    (rest : List TxAccMeta) :
    txAccSpecsAux c all signers seenRev (m :: rest) =
      (match findKeyIdx m.key seenRev.reverse with
        | some j => ({ isDup := true, dupIdx := UInt8.ofNat j } : SerializedAccSpec)
        | none => full c all signers m.key) :: txAccSpecsAux c all signers (m.key :: seenRev) rest := rfl

theorem aux_new (c : Chain) (all : List TxAccMeta) (signers seenRev : List Pubkey) (m : TxAccMeta)
    (rest : List TxAccMeta) (h : findKeyIdx m.key seenRev.reverse = none) :
    txAccSpecsAux c all signers seenRev (m :: rest) =
      full c all signers m.key :: txAccSpecsAux c all signers (m.key :: seenRev) rest := by
  rw [aux_cons, h] <;> rfl

theorem aux_dup (c : Chain) (all : List TxAccMeta) (signers seenRev : List Pubkey) (m : TxAccMeta)
    (rest : List TxAccMeta) (j : Nat) (h : findKeyIdx m.key seenRev.reverse = some j) :
    txAccSpecsAux c all signers seenRev (m :: rest) =
      { isDup := true, dupIdx := UInt8.ofNat j } :: txAccSpecsAux c all signers (m.key :: seenRev) rest := by
  rw [aux_cons, h] <;> rfl

theorem pay_specs (c : Chain) (kS kM kD : Pubkey) (wM wA : Bool) (signers : List Pubkey)
    (hSM : kS ≠ kM) (hSD : kS ≠ kD) (hMD : kM ≠ kD) :
    txAccSpecs c (payMetas kS kM kD wM wA) signers = paySpecs c kS kM kD wM wA signers :=
  (aux_new c (payMetas kS kM kD wM wA) signers [] ⟨kS, true⟩ [⟨kM, wM⟩, ⟨kD, true⟩, ⟨kS, wA⟩]
      (find_nil kS)).trans
    (congrArg (List.cons (full c (payMetas kS kM kD wM wA) signers kS))
      ((aux_new c (payMetas kS kM kD wM wA) signers [kS] ⟨kM, wM⟩ [⟨kD, true⟩, ⟨kS, wA⟩]
          (find_ne hSM (find_nil kM))).trans
        (congrArg (List.cons (full c (payMetas kS kM kD wM wA) signers kM))
          ((aux_new c (payMetas kS kM kD wM wA) signers [kM, kS] ⟨kD, true⟩ [⟨kS, wA⟩]
              (find_ne hSD (find_ne hMD (find_nil kD)))).trans
            (congrArg (List.cons (full c (payMetas kS kM kD wM wA) signers kD))
              (aux_dup c (payMetas kS kM kD wM wA) signers [kD, kM, kS] ⟨kS, wA⟩ [] 0
                (find_hit kS [kM, kD])))))))

theorem stride_full (c : Chain) (all : List TxAccMeta) (signers : List Pubkey) (k : Pubkey) (n : Nat)
    (v : UInt64) (hn : (c.acctOrEmpty k).data.size = n)
    (hv : (UInt64.ofNat n + LeanSVM.ABI.accStrideRoundAdd) &&& LeanSVM.ABI.align8Mask = v) :
    (full c all signers k).stride = v := by
  show (if false = true then (8 : UInt64) else
    (UInt64.ofNat (c.acctOrEmpty k).data.size + LeanSVM.ABI.accStrideRoundAdd) &&& LeanSVM.ABI.align8Mask) = v
  rw [hn]
  exact hv

theorem off_pay (c : Chain) (kS kM kD : Pubkey) (wM wA : Bool) (signers : List Pubkey)
    (sizeS : (c.acctOrEmpty kS).data.size = 165) (sizeM : (c.acctOrEmpty kM).data.size = 82)
    (sizeD : (c.acctOrEmpty kD).data.size = 165) :
    accOffsetNat (paySpecs c kS kM kD wM wA signers) 1 = 10504 ∧
    accOffsetNat (paySpecs c kS kM kD wM wA signers) 2 = 20928 ∧
    accOffsetNat (paySpecs c kS kM kD wM wA signers) 3 = 31432 ∧
    accOffsetNat (paySpecs c kS kM kD wM wA signers) 4 = 31440 := by
  have sS := stride_full c (payMetas kS kM kD wM wA) signers kS 165 10504 sizeS (by decide)
  have sM := stride_full c (payMetas kS kM kD wM wA) signers kM 82 10424 sizeM (by decide)
  have sD := stride_full c (payMetas kS kM kD wM wA) signers kD 165 10504 sizeD (by decide)
  refine ⟨?_, ?_, ?_, ?_⟩
  · show (full c (payMetas kS kM kD wM wA) signers kS).stride.toNat + 0 = 10504
    rw [sS] <;> rfl
  · show (full c (payMetas kS kM kD wM wA) signers kS).stride.toNat +
      ((full c (payMetas kS kM kD wM wA) signers kM).stride.toNat + 0) = 20928
    rw [sS, sM] <;> rfl
  · show (full c (payMetas kS kM kD wM wA) signers kS).stride.toNat +
      ((full c (payMetas kS kM kD wM wA) signers kM).stride.toNat +
        ((full c (payMetas kS kM kD wM wA) signers kD).stride.toNat + 0)) = 31432
    rw [sS, sM, sD] <;> rfl
  · show (full c (payMetas kS kM kD wM wA) signers kS).stride.toNat +
      ((full c (payMetas kS kM kD wM wA) signers kM).stride.toNat +
        ((full c (payMetas kS kM kD wM wA) signers kD).stride.toNat +
          (({ isDup := true, dupIdx := UInt8.ofNat 0 } : SerializedAccSpec).stride.toNat + 0))) = 31440
    rw [sS, sM, sD] <;> rfl

theorem ptr_at {L : List SerializedAccSpec} {k n : Nat} {v : UInt64} (h : accOffsetNat L k = n)
    (hv : ACC_MEM_LO + 8 + UInt64.ofNat n = v) : accPtr ACC_MEM_LO L k = v := by
  show ACC_MEM_LO + 8 + UInt64.ofNat (accOffsetNat L k) = v
  rw [h]
  exact hv

theorem full_bytes {s : SvmState} {b : ByteArray} {n o : Nat} {spec : SerializedAccSpec} (A : Agree s b n)
    (ho : o + 88 ≤ n) (h : ValidAccSlot s (ACC_MEM_LO + UInt64.ofNat o) spec) (nd : spec.isDup = false) :
    b.get! o = LeanSVM.ABI.nonDupMarker ∧ b.get! (o + 1) = spec.isSigner ∧ pk b (o + 8) = spec.key ∧
      pk b (o + 40) = spec.owner ∧ rd .b8 b (o + 72) = spec.lamports ∧ rd .b8 b (o + 80) = spec.dataLen := by
  unfold ValidAccSlot at h
  simp only [nd, Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨h0, h1, _, _, hk, how, hl, hd, _⟩ := h
  have e1 : ACC_MEM_LO + UInt64.ofNat o + LeanSVM.ABI.accIsSignerOffset = ACC_MEM_LO + UInt64.ofNat (o + 1) :=
    adr o 1
  have e8 : LeanSVM.AccountView.keyPtr (ACC_MEM_LO + UInt64.ofNat o) = ACC_MEM_LO + UInt64.ofNat (o + 8) :=
    adr o 8
  have e40 : LeanSVM.AccountView.ownerPtr (ACC_MEM_LO + UInt64.ofNat o) = ACC_MEM_LO + UInt64.ofNat (o + 40) :=
    adr o 40
  have e72 : ACC_MEM_LO + UInt64.ofNat o + LeanSVM.ABI.accLamportsOffset = ACC_MEM_LO + UInt64.ofNat (o + 72) :=
    adr o 72
  have e80 : ACC_MEM_LO + UInt64.ofNat o + LeanSVM.ABI.accDataLenOffset = ACC_MEM_LO + UInt64.ofNat (o + 80) :=
    adr o 80
  rw [e1] at h1
  rw [e8] at hk
  rw [e40] at how
  rw [e72] at hl
  rw [e80] at hd
  exact ⟨(A o (by omega)).symm.trans h0, (A (o + 1) (by omega)).symm.trans h1,
    (Agree.pk A (o + 8) (by omega)).symm.trans hk, (Agree.pk A (o + 40) (by omega)).symm.trans how,
    (Agree.u64 A (o + 72) (by omega)).symm.trans hl, (Agree.u64 A (o + 80) (by omega)).symm.trans hd⟩

theorem dup_byte {s : SvmState} {b : ByteArray} {n o : Nat} {spec : SerializedAccSpec} (A : Agree s b n)
    (ho : o < n) (h : ValidAccSlot s (ACC_MEM_LO + UInt64.ofNat o) spec) (d : spec.isDup = true) :
    b.get! o = spec.dupIdx := by
  unfold ValidAccSlot at h
  rw [d] at h
  have h' : s.readU8 (ACC_MEM_LO + UInt64.ofNat o) = spec.dupIdx ∧ spec.dupIdx ≠ LeanSVM.ABI.nonDupMarker := h
  exact (A o ho).symm.trans h'.1

theorem at_pre {s : SvmState} {b : ByteArray} {n o : Nat} {a : ChainAcct} (A : Agree s b n)
    (ho : o + 253 ≤ n) (own : pk b (o + 40) = a.owner) (lam : rd .b8 b (o + 72) = a.lamports)
    (size : a.data.size = 165)
    (bytes : ∀ i, i < 165 → s.mem (ACC_MEM_LO + UInt64.ofNat (o + 88 + i)) = byteArrayRead a.data i) :
    At b (o + 40) (o + 72) (o + 88) a :=
  ⟨own.symm, lam.symm, size, fun i hi => (bytes i hi).symm.trans (A (o + 88 + i) (by omega))⟩

theorem at_post {s : SvmState} {d : ByteArray} {n o : Nat} (A : Agree s d n) (ho : o + 253 ≤ n)
    (hlen : rd .b8 d (o + 80) = 165) (key : Pubkey) (e : Bool) :
    At d (o + 40) (o + 72) (o + 88) (readChainAcctFromSlot s key (ACC_MEM_LO + UInt64.ofNat o) e) := by
  have e40 : LeanSVM.AccountView.ownerPtr (ACC_MEM_LO + UInt64.ofNat o) = ACC_MEM_LO + UInt64.ofNat (o + 40) :=
    adr o 40
  have e72 : ACC_MEM_LO + UInt64.ofNat o + LeanSVM.ABI.accLamportsOffset = ACC_MEM_LO + UInt64.ofNat (o + 72) :=
    adr o 72
  have e80 : ACC_MEM_LO + UInt64.ofNat o + LeanSVM.ABI.accDataLenOffset = ACC_MEM_LO + UInt64.ofNat (o + 80) :=
    adr o 80
  have hl : s.readU64 (ACC_MEM_LO + UInt64.ofNat o + LeanSVM.ABI.accDataLenOffset) = 165 := by
    rw [e80, Agree.u64 A (o + 80) (by omega)]
    exact hlen
  refine ⟨?_, ?_, ?_, ?_⟩
  · show readPubkey s (LeanSVM.AccountView.ownerPtr (ACC_MEM_LO + UInt64.ofNat o)) = pk d (o + 40)
    rw [e40]
    exact Agree.pk A (o + 40) (by omega)
  · show s.readU64 (ACC_MEM_LO + UInt64.ofNat o + LeanSVM.ABI.accLamportsOffset) = rd .b8 d (o + 72)
    rw [e72]
    exact Agree.u64 A (o + 72) (by omega)
  · show (readByteArray s (LeanSVM.AccountView.dataPtr (ACC_MEM_LO + UInt64.ofNat o))
      (s.readU64 (ACC_MEM_LO + UInt64.ofNat o + LeanSVM.ABI.accDataLenOffset)).toNat).size = 165
    rw [hl]
    simp [readByteArray, ByteArray.size]
  · intro i hi
    show byteArrayRead (readByteArray s (LeanSVM.AccountView.dataPtr (ACC_MEM_LO + UInt64.ofNat o))
      (s.readU64 (ACC_MEM_LO + UInt64.ofNat o + LeanSVM.ABI.accDataLenOffset)).toNat) i = d.get! (o + 88 + i)
    rw [hl, byteArrayRead_readByteArray s _ _ i (show i < (165 : UInt64).toNat from hi), data_adr o i]
    exact A (o + 88 + i) (by omega)

structure Slot (b : ByteArray) (o : Nat) (a : ChainAcct) : Prop where
  owner : pk b (o + 40) = a.owner
  lamports : rd .b8 b (o + 72) = a.lamports
  len : rd .b8 b (o + 80) = UInt64.ofNat a.data.size
  byte : ∀ i, i < a.data.size → b.get! (o + 88 + i) = byteArrayRead a.data i

theorem slot_pre {s : SvmState} {b : ByteArray} {n o : Nat} {a : ChainAcct} (A : Agree s b n)
    (ho : o + 88 + a.data.size ≤ n) (own : pk b (o + 40) = a.owner) (lam : rd .b8 b (o + 72) = a.lamports)
    (len : rd .b8 b (o + 80) = UInt64.ofNat a.data.size)
    (bytes : ∀ i, i < a.data.size → s.mem (ACC_MEM_LO + UInt64.ofNat (o + 88 + i)) = byteArrayRead a.data i) :
    Slot b o a :=
  ⟨own, lam, len, fun i hi => (A (o + 88 + i) (by omega)).symm.trans (bytes i hi)⟩

theorem bytes_ext {a b : ByteArray} (hsz : a.size = b.size)
    (h : ∀ i : Nat, i < a.size → byteArrayRead a i = byteArrayRead b i) : a = b := by
  cases a with | mk da =>
  cases b with | mk db =>
  congr 1; apply Array.ext hsz
  intro i hi1 hi2
  have hEq := h i hi1; unfold byteArrayRead at hEq
  change (if h1 : i < da.size then da[i]'h1 else 0) = (if h2 : i < db.size then db[i]'h2 else 0) at hEq
  simpa [hi1, hi2] using hEq

theorem read_size (s : SvmState) (p : UInt64) (n : Nat) : (readByteArray s p n).size = n := by
  simp [readByteArray, ByteArray.size]

theorem slot_keep {sPost : SvmState} {inp d : ByteArray} {n o : Nat} {a : ChainAcct}
    (A : Agree sPost d n) (S : Slot inp o a) (small : a.data.size < 2 ^ 64) (ho : o + 88 + a.data.size ≤ n)
    (same : ∀ i, o ≤ i → i < o + 88 + a.data.size → d.get! i = inp.get! i) (key : Pubkey) (e : Bool) :
    (readChainAcctFromSlot sPost key (ACC_MEM_LO + UInt64.ofNat o) e).owner = a.owner ∧
      (readChainAcctFromSlot sPost key (ACC_MEM_LO + UInt64.ofNat o) e).lamports = a.lamports ∧
      (readChainAcctFromSlot sPost key (ACC_MEM_LO + UInt64.ofNat o) e).data = a.data := by
  have e40 : LeanSVM.AccountView.ownerPtr (ACC_MEM_LO + UInt64.ofNat o) = ACC_MEM_LO + UInt64.ofNat (o + 40) :=
    adr o 40
  have e72 : ACC_MEM_LO + UInt64.ofNat o + LeanSVM.ABI.accLamportsOffset = ACC_MEM_LO + UInt64.ofNat (o + 72) :=
    adr o 72
  have e80 : ACC_MEM_LO + UInt64.ofNat o + LeanSVM.ABI.accDataLenOffset = ACC_MEM_LO + UInt64.ofNat (o + 80) :=
    adr o 80
  have hn : (UInt64.ofNat a.data.size).toNat = a.data.size := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt small]
  have hl : sPost.readU64 (ACC_MEM_LO + UInt64.ofNat o + LeanSVM.ABI.accDataLenOffset) =
      UInt64.ofNat a.data.size := by
    rw [e80, Agree.u64 A (o + 80) (by omega)]
    exact (TransferChecked.r64_congr d inp (o + 80) (fun i h1 h2 => same i (by omega) (by omega))).trans S.len
  have hOwner : (readChainAcctFromSlot sPost key (ACC_MEM_LO + UInt64.ofNat o) e).owner = a.owner := by
    show readPubkey sPost (LeanSVM.AccountView.ownerPtr (ACC_MEM_LO + UInt64.ofNat o)) = a.owner
    rw [e40, Agree.pk A (o + 40) (by omega)]
    exact (pk_congr d inp (o + 40) (fun i h1 h2 => same i (by omega) (by omega))).trans S.owner
  have hLam : (readChainAcctFromSlot sPost key (ACC_MEM_LO + UInt64.ofNat o) e).lamports = a.lamports := by
    show sPost.readU64 (ACC_MEM_LO + UInt64.ofNat o + LeanSVM.ABI.accLamportsOffset) = a.lamports
    rw [e72, Agree.u64 A (o + 72) (by omega)]
    exact (TransferChecked.r64_congr d inp (o + 72) (fun i h1 h2 => same i (by omega) (by omega))).trans
      S.lamports
  have hData : (readChainAcctFromSlot sPost key (ACC_MEM_LO + UInt64.ofNat o) e).data = a.data := by
    show readByteArray sPost (LeanSVM.AccountView.dataPtr (ACC_MEM_LO + UInt64.ofNat o))
      (sPost.readU64 (ACC_MEM_LO + UInt64.ofNat o + LeanSVM.ABI.accDataLenOffset)).toNat = a.data
    rw [hl, hn]
    refine bytes_ext (read_size _ _ _) (fun i hi => ?_)
    have hi' : i < a.data.size := by
      rw [read_size] at hi
      exact hi
    rw [byteArrayRead_readByteArray sPost _ _ i hi', data_adr o i, A (o + 88 + i) (by omega),
      same (o + 88 + i) (by omega) (by omega)]
    exact S.byte i hi'
  exact ⟨hOwner, hLam, hData⟩

theorem slot_same {sPost : SvmState} {inp d : ByteArray} {n o : Nat} {a : ChainAcct}
    (A : Agree sPost d n) (S : Slot inp o a) (small : a.data.size < 2 ^ 64) (ho : o + 88 + a.data.size ≤ n)
    (same : ∀ i, o ≤ i → i < o + 88 + a.data.size → d.get! i = inp.get! i) (key : Pubkey) (e : Bool)
    (look : Pubkey → ChainAcct) (rentMin : Nat) (signers : List Pubkey) :
    TokenProgramRule look rentMin signers a
      (some (readChainAcctFromSlot sPost key (ACC_MEM_LO + UInt64.ofNat o) e)) := by
  obtain ⟨hOwner, hLam, hData⟩ := slot_keep A S small ho same key e
  exact LeanSVM.Verify.TokenProgramRule.same_data hOwner (Nat.le_of_eq (congrArg UInt64.toNat hLam.symm)) hData

theorem go_cons (allM : List TxAccMeta) (allS : List SerializedAccSpec) (sPost : SvmState) (idx : Nat)
    (m : TxAccMeta) (ms : List TxAccMeta) (sp : SerializedAccSpec) (ss : List SerializedAccSpec)
    (acc : Pubkey → Option ChainAcct) :
    commitIxAcctsGo allM allS sPost idx (m :: ms) (sp :: ss) acc =
      commitIxAcctsGo allM allS sPost (idx + 1) ms ss
        (if metaIsWritable allM m.key && !sp.isDup then
          fun k => if k == m.key then
            some (readChainAcctFromSlot sPost m.key (accPtr ACC_MEM_LO allS idx) (sp.isExecutable != 0))
          else acc k
        else acc) := rfl

theorem go_write (allM : List TxAccMeta) (allS : List SerializedAccSpec) (sPost : SvmState) (idx : Nat)
    (m : TxAccMeta) (ms : List TxAccMeta) (sp : SerializedAccSpec) (ss : List SerializedAccSpec)
    (acc : Pubkey → Option ChainAcct) (h : (metaIsWritable allM m.key && !sp.isDup) = true) :
    commitIxAcctsGo allM allS sPost idx (m :: ms) (sp :: ss) acc =
      commitIxAcctsGo allM allS sPost (idx + 1) ms ss
        (fun k => if k == m.key then
          some (readChainAcctFromSlot sPost m.key (accPtr ACC_MEM_LO allS idx) (sp.isExecutable != 0))
        else acc k) := by
  rw [go_cons, if_pos h]

theorem go_skip (allM : List TxAccMeta) (allS : List SerializedAccSpec) (sPost : SvmState) (idx : Nat)
    (m : TxAccMeta) (ms : List TxAccMeta) (sp : SerializedAccSpec) (ss : List SerializedAccSpec)
    (acc : Pubkey → Option ChainAcct) (h : (metaIsWritable allM m.key && !sp.isDup) = false) :
    commitIxAcctsGo allM allS sPost idx (m :: ms) (sp :: ss) acc =
      commitIxAcctsGo allM allS sPost (idx + 1) ms ss acc := by
  have hn : ¬ ((metaIsWritable allM m.key && !sp.isDup) = true) := by
    rw [h]
    decide
  rw [go_cons, if_neg hn]

theorem go_all (allM : List TxAccMeta) (allS : List SerializedAccSpec) (sPost : SvmState)
    (m0 m1 m2 m3 : TxAccMeta) (s0 s1 s2 s3 : SerializedAccSpec) (acc : Pubkey → Option ChainAcct)
    (b0 b1 b2 b3 : Bool)
    (h0 : (metaIsWritable allM m0.key && !s0.isDup) = b0)
    (h1 : (metaIsWritable allM m1.key && !s1.isDup) = b1)
    (h2 : (metaIsWritable allM m2.key && !s2.isDup) = b2)
    (h3 : (metaIsWritable allM m3.key && !s3.isDup) = b3) :
    commitIxAcctsGo allM allS sPost 0 [m0, m1, m2, m3] [s0, s1, s2, s3] acc =
      fun k =>
        if b3 && k == m3.key then
          some (readChainAcctFromSlot sPost m3.key (accPtr ACC_MEM_LO allS 3) (s3.isExecutable != 0))
        else if b2 && k == m2.key then
          some (readChainAcctFromSlot sPost m2.key (accPtr ACC_MEM_LO allS 2) (s2.isExecutable != 0))
        else if b1 && k == m1.key then
          some (readChainAcctFromSlot sPost m1.key (accPtr ACC_MEM_LO allS 1) (s1.isExecutable != 0))
        else if b0 && k == m0.key then
          some (readChainAcctFromSlot sPost m0.key (accPtr ACC_MEM_LO allS 0) (s0.isExecutable != 0))
        else acc k := by
  rw [go_cons allM allS sPost 0 m0 _ s0 _ acc, go_cons allM allS sPost (0 + 1) m1 _ s1 _ _,
    go_cons allM allS sPost (0 + 1 + 1) m2 _ s2 _ _, go_cons allM allS sPost (0 + 1 + 1 + 1) m3 _ s3 _ _,
    h0, h1, h2, h3]
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> rfl

theorem writable_src (kS kM kD : Pubkey) (wM wA : Bool) : metaIsWritable (payMetas kS kM kD wM wA) kS = true := by
  show ((kS == kS && true) || _) = true
  rw [beq_self_eq_true] <;> rfl

theorem writable_mint (kS kM kD : Pubkey) (wM wA : Bool) (hSM : kS ≠ kM) (hMD : kM ≠ kD) :
    metaIsWritable (payMetas kS kM kD wM wA) kM = wM := by
  show ((kS == kM && true) || ((kM == kM && wM) || ((kD == kM && true) || ((kS == kM && wA) || false)))) = wM
  rw [beq_false_of_ne hSM, beq_false_of_ne (Ne.symm hMD), beq_self_eq_true] <;> (cases wM <;> rfl)

theorem writable_dst (kS kM kD : Pubkey) (wM wA : Bool) (hSD : kS ≠ kD) (hMD : kM ≠ kD) :
    metaIsWritable (payMetas kS kM kD wM wA) kD = true := by
  show ((kS == kD && true) || ((kM == kD && wM) || ((kD == kD && true) || ((kS == kD && wA) || false)))) = true
  rw [beq_false_of_ne hSD, beq_false_of_ne hMD, beq_self_eq_true] <;> rfl

theorem commit_pay (c : Chain) (kS kM kD : Pubkey) (wM wA : Bool) (signers : List Pubkey) (sPost : SvmState)
    (hSM : kS ≠ kM) (hSD : kS ≠ kD) (hMD : kM ≠ kD)
    (sizeS : (c.acctOrEmpty kS).data.size = 165) (sizeM : (c.acctOrEmpty kM).data.size = 82) :
    ∃ eS eM eD : Bool, ∀ k, (commitIx c (payMetas kS kM kD wM wA) signers sPost).accts k =
      if k == kD then some (readChainAcctFromSlot sPost kD (ACC_MEM_LO + UInt64.ofNat 20936) eD)
      else if wM && k == kM then some (readChainAcctFromSlot sPost kM (ACC_MEM_LO + UInt64.ofNat 10512) eM)
      else if k == kS then some (readChainAcctFromSlot sPost kS (ACC_MEM_LO + UInt64.ofNat 8) eS)
      else c.accts k := by
  refine ⟨(full c (payMetas kS kM kD wM wA) signers kS).isExecutable != 0,
    (full c (payMetas kS kM kD wM wA) signers kM).isExecutable != 0,
    (full c (payMetas kS kM kD wM wA) signers kD).isExecutable != 0, fun k => ?_⟩
  have sS := stride_full c (payMetas kS kM kD wM wA) signers kS 165 10504 sizeS (by decide)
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
  have hw0 : (metaIsWritable (payMetas kS kM kD wM wA) kS && !false) = true := by
    rw [writable_src] <;> rfl
  have hw1 : (metaIsWritable (payMetas kS kM kD wM wA) kM && !false) = wM := by
    rw [writable_mint kS kM kD wM wA hSM hMD] <;> (cases wM <;> rfl)
  have hw2 : (metaIsWritable (payMetas kS kM kD wM wA) kD && !false) = true := by
    rw [writable_dst kS kM kD wM wA hSD hMD] <;> rfl
  have hw3 : (metaIsWritable (payMetas kS kM kD wM wA) kS && !true) = false := by
    rw [writable_src] <;> rfl
  have e0 := go_all (payMetas kS kM kD wM wA) (paySpecs c kS kM kD wM wA signers) sPost ⟨kS, true⟩ ⟨kM, wM⟩
    ⟨kD, true⟩ ⟨kS, wA⟩ (full c (payMetas kS kM kD wM wA) signers kS)
    (full c (payMetas kS kM kD wM wA) signers kM) (full c (payMetas kS kM kD wM wA) signers kD)
    { isDup := true, dupIdx := UInt8.ofNat 0 } c.accts true wM true false hw0 hw1 hw2 hw3
  rw [p0, p1, p2] at e0
  show commitIxAcctsGo (payMetas kS kM kD wM wA) (txAccSpecs c (payMetas kS kM kD wM wA) signers) sPost 0
    (payMetas kS kM kD wM wA) (txAccSpecs c (payMetas kS kM kD wM wA) signers) c.accts k = _
  rw [pay_specs c kS kM kD wM wA signers hSM hSD hMD]
  first
    | exact congrFun e0 k
    | (have e1 := congrFun e0 k
       simp only [Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte] at e1
       exact e1)

def payRegion (c : Chain) (kS kM kD : Pubkey) (wM wA : Bool) (signers : List Pubkey) (ix : ByteArray) : ByteArray :=
  region (serializeTx c (payMetas kS kM kD wM wA) signers ix splTokenProgId) (31488 + ix.size)

structure Serialized (c : Chain) (kS kM kD : Pubkey) (signers : List Pubkey) (inp : ByteArray) : Prop where
  guard : Guard inp
  src : At inp 48 80 96 (c.acctOrEmpty kS)
  dst : At inp 20976 21008 21024 (c.acctOrEmpty kD)
  signed : rd .b1 inp 9 ≠ 0 → pk inp 16 ∈ signers
  mint : Slot inp 10512 (c.acctOrEmpty kM)

structure SerializedIx (kS kM : Pubkey) (signers : List Pubkey) (ix inp : ByteArray) : Prop where
  signer : inp.get! 9 = if signers.contains kS then 1 else 0
  srcKey : pk inp 16 = kS
  mintKey : pk inp 10520 = kM
  ixLen : rd .b8 inp 31448 = UInt64.ofNat ix.size
  ixByte : ∀ i, i < ix.size → byteArrayRead ix i = inp.get! (31456 + i)

theorem nondup_of {specs L : List SerializedAccSpec} (e : specs = L) (k : Nat) (hk : k < specs.length)
    (hk' : k < L.length) (h : (L[k]'hk').isDup = false) : (specs[k]'hk).isDup = false := by
  subst e
  exact h

theorem forall_pay {P : TxAccMeta → Prop} {kS kM kD : Pubkey} {wM wA : Bool} (h1 : P ⟨kS, true⟩)
    (h2 : P ⟨kM, wM⟩) (h3 : P ⟨kD, true⟩) (h4 : P ⟨kS, wA⟩) : ∀ m ∈ payMetas kS kM kD wM wA, P m := by
  intro m hm
  unfold payMetas at hm
  rcases List.mem_cons.mp hm with rfl | hm
  · exact h1
  rcases List.mem_cons.mp hm with rfl | hm
  · exact h2
  rcases List.mem_cons.mp hm with rfl | hm
  · exact h3
  rcases List.mem_cons.mp hm with rfl | hm
  · exact h4
  · cases hm

theorem serialized_pay_both (c : Chain) (kS kM kD : Pubkey) (wM wA : Bool) (signers : List Pubkey)
    (ix : ByteArray) (hSM : kS ≠ kM) (hSD : kS ≠ kD) (hMD : kM ≠ kD)
    (sizeS : (c.acctOrEmpty kS).data.size = 165) (sizeM : (c.acctOrEmpty kM).data.size = 82)
    (sizeD : (c.acctOrEmpty kD).data.size = 165)
    (ix0 : 0 < ix.size) (ixSmall : ix.size < 2 ^ 32) (tag : byteArrayRead ix 0 = 12) :
    Serialized c kS kM kD signers (payRegion c kS kM kD wM wA signers ix) ∧
      SerializedIx kS kM signers ix (payRegion c kS kM kD wM wA signers ix) := by
  have hspecs := pay_specs c kS kM kD wM wA signers hSM hSD hMD
  obtain ⟨o1, o2, o3, o4⟩ := off_pay c kS kM kD wM wA signers sizeS sizeM sizeD
  have p0 : accPtr ACC_MEM_LO (paySpecs c kS kM kD wM wA signers) 0 = ACC_MEM_LO + UInt64.ofNat 8 :=
    ptr_at (n := 0) rfl (by decide)
  have p1 : accPtr ACC_MEM_LO (paySpecs c kS kM kD wM wA signers) 1 = ACC_MEM_LO + UInt64.ofNat 10512 :=
    ptr_at o1 (by decide)
  have p2 : accPtr ACC_MEM_LO (paySpecs c kS kM kD wM wA signers) 2 = ACC_MEM_LO + UInt64.ofNat 20936 :=
    ptr_at o2 (by decide)
  have p3 : accPtr ACC_MEM_LO (paySpecs c kS kM kD wM wA signers) 3 = ACC_MEM_LO + UInt64.ofNat 31440 :=
    ptr_at o3 (by decide)
  have p4 : afterAccsPtr ACC_MEM_LO (paySpecs c kS kM kD wM wA signers) = ACC_MEM_LO + UInt64.ofNat 31448 := by
    show accPtr ACC_MEM_LO (paySpecs c kS kM kD wM wA signers) 4 = _
    exact ptr_at o4 (by decide)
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
  have V := serializeTx_valid_input c (payMetas kS kM kD wM wA) signers ix splTokenProgId
    (show 4 ≤ 255 from by omega) hDS hNW
  rw [hspecs] at V

  have hdS : ∀ i, i < 165 → (serializeTx c (payMetas kS kM kD wM wA) signers ix splTokenProgId).mem
      (ACC_MEM_LO + UInt64.ofNat (8 + 88 + i)) = byteArrayRead (c.acctOrEmpty kS).data i := by
    intro i hi
    have h := serializeTx_data_byte c (payMetas kS kM kD wM wA) signers ix splTokenProgId hDS hNW (k := 0)
      (show 0 < 4 from by omega) (nondup_of hspecs 0 _ (show 0 < 4 from by omega) rfl) (i := i)
      (show i < (c.acctOrEmpty kS).data.size from by omega)
    rw [hspecs, p0, data_adr 8 i] at h
    exact h
  have hdD : ∀ i, i < 165 → (serializeTx c (payMetas kS kM kD wM wA) signers ix splTokenProgId).mem
      (ACC_MEM_LO + UInt64.ofNat (20936 + 88 + i)) = byteArrayRead (c.acctOrEmpty kD).data i := by
    intro i hi
    have h := serializeTx_data_byte c (payMetas kS kM kD wM wA) signers ix splTokenProgId hDS hNW (k := 2)
      (show 2 < 4 from by omega) (nondup_of hspecs 2 _ (show 2 < 4 from by omega) rfl) (i := i)
      (show i < (c.acctOrEmpty kD).data.size from by omega)
    rw [hspecs, p2, data_adr 20936 i] at h
    exact h
  have hdM : ∀ i, i < (c.acctOrEmpty kM).data.size →
      (serializeTx c (payMetas kS kM kD wM wA) signers ix splTokenProgId).mem
        (ACC_MEM_LO + UInt64.ofNat (10512 + 88 + i)) = byteArrayRead (c.acctOrEmpty kM).data i := by
    intro i hi
    have h := serializeTx_data_byte c (payMetas kS kM kD wM wA) signers ix splTokenProgId hDS hNW (k := 1)
      (show 1 < 4 from by omega) (nondup_of hspecs 1 _ (show 1 < 4 from by omega) rfl) (i := i)
      (show i < (c.acctOrEmpty kM).data.size from hi)
    rw [hspecs, p1, data_adr 10512 i] at h
    exact h
  have hix : (serializeTx c (payMetas kS kM kD wM wA) signers ix splTokenProgId).mem
      (ACC_MEM_LO + UInt64.ofNat 31456) = 12 := by
    have h := serializeTx_ix_byte c (payMetas kS kM kD wM wA) signers ix splTokenProgId hNW (i := 0) ix0
    have e : ACC_MEM_LO + UInt64.ofNat 31448 + 8 + UInt64.ofNat 0 = ACC_MEM_LO + UInt64.ofNat 31456 := by decide
    rw [hspecs, p4, e, tag] at h
    exact h
  have hixs : ∀ i, i < ix.size → (serializeTx c (payMetas kS kM kD wM wA) signers ix splTokenProgId).mem
      (ACC_MEM_LO + UInt64.ofNat (31456 + i)) = byteArrayRead ix i := by
    intro i hi
    have h := serializeTx_ix_byte c (payMetas kS kM kD wM wA) signers ix splTokenProgId hNW (i := i) hi
    have e : ACC_MEM_LO + UInt64.ofNat 31448 + 8 = ACC_MEM_LO + UInt64.ofNat 31456 := by decide
    rw [hspecs, p4, e, adr 31456 i] at h
    exact h
  have A : Agree (serializeTx c (payMetas kS kM kD wM wA) signers ix splTokenProgId)
      (payRegion c kS kM kD wM wA signers ix) (31488 + ix.size) := region_agree _ _
  have hsz : (payRegion c kS kM kD wM wA signers ix).size = 31488 + ix.size := region_size _ _
  generalize payRegion c kS kM kD wM wA signers ix = inp at A hsz ⊢
  generalize serializeTx c (payMetas kS kM kD wM wA) signers ix splTokenProgId = s at V hdS hdD hdM hix hixs A

  have v0 := V.slotsValid 0 (show 0 < 4 from by omega)
  have v1 := V.slotsValid 1 (show 1 < 4 from by omega)
  have v2 := V.slotsValid 2 (show 2 < 4 from by omega)
  have v3 := V.slotsValid 3 (show 3 < 4 from by omega)
  rw [p0] at v0
  rw [p1] at v1
  rw [p2] at v2
  rw [p3] at v3
  obtain ⟨_, sg, kk, owS, lamS, lenS⟩ :=
    full_bytes (o := 8) (spec := full c (payMetas kS kM kD wM wA) signers kS) A (by omega) v0 rfl
  obtain ⟨mM, _, kkM, owM, lamM, lenM⟩ :=
    full_bytes (o := 10512) (spec := full c (payMetas kS kM kD wM wA) signers kM) A (by omega) v1 rfl
  obtain ⟨mD, _, _, owD, lamD, lenD⟩ :=
    full_bytes (o := 20936) (spec := full c (payMetas kS kM kD wM wA) signers kD) A (by omega) v2 rfl
  have mA : inp.get! 31440 = UInt8.ofNat 0 := dup_byte (o := 31440) A (by omega) v3 rfl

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
  have q7 : rd .b1 inp 31440 = 0 := by
    show (inp.get! 31440).toUInt64 = 0
    rw [mA] <;> rfl
  have q8 : rd .b1 inp 31456 = 12 := by
    show (inp.get! 31456).toUInt64 = 12
    rw [← A 31456 (by omega), hix] <;> rfl
  have hne : UInt64.ofNat ix.size ≠ 0 := by
    intro h0
    have h1 := congrArg UInt64.toNat h0
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at h1
    have h2 : (0 : UInt64).toNat = 0 := rfl
    omega
  have q9 : evalJcc64 .eq (rd .b8 inp 31448) 0 = false := by
    have h := Agree.u64 A 31448 (by omega)
    rw [← p4, V.ixLenEq] at h
    show (rd .b8 inp 31448 == 0) = false
    rw [← h]
    exact beq_false_of_ne hne

  have hAS : At inp 48 80 96 (c.acctOrEmpty kS) := at_pre (o := 8) A (by omega) owS lamS sizeS hdS
  have hAD : At inp 20976 21008 21024 (c.acctOrEmpty kD) := at_pre (o := 20936) A (by omega) owD lamD sizeD hdD

  have sg' : inp.get! 9 = if signers.contains kS then 1 else 0 := sg
  have kk' : pk inp 16 = kS := kk
  have hM : Slot inp 10512 (c.acctOrEmpty kM) :=
    slot_pre (o := 10512) (a := c.acctOrEmpty kM) A (by omega) owM lamM lenM hdM
  have kkM' : pk inp 10520 = kM := kkM
  have hlen : rd .b8 inp 31448 = UInt64.ofNat ix.size := by
    have h := Agree.u64 A 31448 (by omega)
    rw [← p4, V.ixLenEq] at h
    exact h.symm
  refine ⟨⟨⟨by omega, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9⟩, hAS, hAD, fun h9 => ?_, hM⟩,
    ⟨sg', kk', kkM', hlen, fun i hi => (hixs i hi).symm.trans (A (31456 + i) (by omega))⟩⟩
  rw [kk']
  by_cases hc : signers.contains kS = true
  · exact List.contains_iff_mem.mp hc
  · exfalso
    apply h9
    show (inp.get! 9).toUInt64 = 0
    rw [sg', if_neg hc] <;> rfl

theorem serialized_pay (c : Chain) (kS kM kD : Pubkey) (wM wA : Bool) (signers : List Pubkey) (ix : ByteArray)
    (hSM : kS ≠ kM) (hSD : kS ≠ kD) (hMD : kM ≠ kD)
    (sizeS : (c.acctOrEmpty kS).data.size = 165) (sizeM : (c.acctOrEmpty kM).data.size = 82)
    (sizeD : (c.acctOrEmpty kD).data.size = 165)
    (ix0 : 0 < ix.size) (ixSmall : ix.size < 2 ^ 32) (tag : byteArrayRead ix 0 = 12) :
    Serialized c kS kM kD signers (payRegion c kS kM kD wM wA signers ix) :=
  (serialized_pay_both c kS kM kD wM wA signers ix hSM hSD hMD sizeS sizeM sizeD ix0 ixSmall tag).1

structure ChainInvariant (aS aD : ChainAcct) : Prop where
  amounts : aS.splAmount.toNat + aD.splAmount.toNat < 2 ^ 64
  lamports : aS.lamports.toNat + aD.lamports.toNat < 2 ^ 64
  covered : byteArrayRead aS.data 109 = 1 → aS.splAmount.toNat ≤ aS.lamports.toNat
  tags : aD.splIsNative ≠ 0 → byteArrayRead aS.data 109 = 1

theorem invariant_of_chain {inp : ByteArray} {aS aD : ChainAcct} (hS : At inp 48 80 96 aS)
    (hD : At inp 20976 21008 21024 aD) (I : ChainInvariant aS aD) : Invariant inp aD := by
  have eS : aS.splAmount = rd .b8 inp 160 := hS.r64 64 (by omega)
  have eD : aD.splAmount = rd .b8 inp 21088 := hD.r64 64 (by omega)
  have lS : aS.lamports = rd .b8 inp 80 := hS.lamports
  have lD : aD.lamports = rd .b8 inp 21008 := hD.lamports
  have tg : byteArrayRead aS.data 109 = inp.get! 205 := hS.byte 109 (by omega)
  have h1 := I.amounts
  have h2 := I.lamports
  rw [eS, eD] at h1
  rw [lS, lD] at h2
  refine ⟨h1, h2, fun hn => ?_, fun hn => ?_⟩
  · have hc := I.covered (tg.trans (byte_one _ hn))
    rw [eS, lS] at hc
    exact hc
  · show (inp.get! 205).toUInt64 = 1
    rw [← tg, I.tags hn] <;> rfl

theorem pay_out_joins (sys : SyscallHandler) (m : GuestMem) (cu : Int64) (stk : ByteArray) (fp : Nat)
    (x0 x2 x3 x4 x5 x6 x7 x8 x9 x10 : UInt64)
    (c : Chain) (kS kM kD : Pubkey) (wM wA : Bool) (signers : List Pubkey) (ix : ByteArray) (rentMin : Nat)
    (hSM : kS ≠ kM) (hSD : kS ≠ kD) (hMD : kM ≠ kD)
    (sizeS : (c.acctOrEmpty kS).data.size = 165) (sizeM : (c.acctOrEmpty kM).data.size = 82)
    (sizeD : (c.acctOrEmpty kD).data.size = 165)
    (ix0 : 0 < ix.size) (ixSmall : ix.size < 2 ^ 32) (tag : byteArrayRead ix 0 = 12)
    (I : ChainInvariant (c.acctOrEmpty kS) (c.acctOrEmpty kD))
    (L : Layout m (payRegion c kS kM kD wM wA signers ix)) (F : Frame m stk x10 fp) (hc : (218 : Int) ≤ cu.toInt) :
    ∃ prog o, load elf = .ok prog ∧ prog.entryPc = 225 ∧
      Reaches prog sys (mkSt x0 0x400000000 x2 x3 x4 x5 x6 x7 x8 x9 x10 225 cu #[] m) o ∧
      viewS o = transferCheckedSelfSpec (payRegion c kS kM kD wM wA signers ix) ∧
      ((∃ code custom, viewS o = .err code custom) ∨
        (∃ d, viewS o = .ok 0 d ∧ ∀ sPost : SvmState,
          (∀ i, i < 31488 + ix.size → sPost.mem (ACC_MEM_LO + UInt64.ofNat i) = d.get! i) →
          ∀ k, TokenProgramRule c.acctOrEmpty rentMin signers (c.acctOrEmpty k)
            ((commitIx c (payMetas kS kM kD wM wA) signers sPost).accts k))) := by
  have S := serialized_pay c kS kM kD wM wA signers ix hSM hSD hMD sizeS sizeM sizeD ix0 ixSmall tag
  have hsz : (payRegion c kS kM kD wM wA signers ix).size = 31488 + ix.size := region_size _ _
  obtain ⟨p, o, hp, he, hr, hv, h⟩ :=
    RuleSelf.token_rule_on_mainnet_of_invariant sys m (payRegion c kS kM kD wM wA signers ix) cu stk fp
      x0 x2 x3 x4 x5 x6 x7 x8 x9 x10 L F hc S.guard c.acctOrEmpty rentMin signers (c.acctOrEmpty kS)
      (c.acctOrEmpty kD) S.src S.dst S.signed (invariant_of_chain S.src S.dst I)
  refine ⟨p, o, hp, he, hr, hv, ?_⟩
  rcases h with h | ⟨d, hd, h⟩
  · exact .inl h
  · refine .inr ⟨d, hd, fun sPost hpost k => ?_⟩
    have hspec : transferCheckedSelfSpec (payRegion c kS kM kD wM wA signers ix) = .ok 0 d := hv.symm.trans hd
    have Fx := facts_of_after (by omega) (after_of_ok hspec).2
    have lS : rd .b8 d 88 = 165 :=
      (TransferChecked.r64_congr d _ 88 (fun i h1 h2 =>
        Fx.get i (by omega) (by omega) (by omega) (by omega) (by omega))).trans S.guard.hq2
    have lD : rd .b8 d 21016 = 165 :=
      (TransferChecked.r64_congr d _ 21016 (fun i h1 h2 =>
        Fx.get i (by omega) (by omega) (by omega) (by omega) (by omega))).trans S.guard.hq6
    obtain ⟨eS, eM, eD, hcommit⟩ := commit_pay c kS kM kD wM wA signers sPost hSM hSD hMD sizeS sizeM
    have hBS : At d 48 80 96 (readChainAcctFromSlot sPost kS (ACC_MEM_LO + UInt64.ofNat 8) eS) :=
      at_post (o := 8) hpost (by omega) lS kS eS
    have hBD : At d 20976 21008 21024 (readChainAcctFromSlot sPost kD (ACC_MEM_LO + UInt64.ofNat 20936) eD) :=
      at_post (o := 20936) hpost (by omega) lD kD eD
    obtain ⟨rS, rD⟩ := h _ _ hBS hBD
    rw [hcommit k]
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

end Bytes.Join
