import JoinFour
import Works

open LeanSvmJit.Sbpf Bytes Bytes.Token Bytes.TransferChecked Bytes.Rule Bytes.Join Bytes.JoinFour Bytes.Works
open LeanSVM (ACC_MEM_LO SvmState)
open LeanSVM.Verify (ChainAcct Pubkey byteArrayRead byteArrayReadU32 byteArrayReadU64 byteArrayReadPubkey
  splTokenProgId splToken2022ProgId Chain commitIx readChainAcctFromSlot Transferred)
open LeanSVM.Verify.ConstructiveChainAuto (SplTransferFacts)

namespace Bytes.WorksFour

set_option maxRecDepth 65536

theorem finish_eq (inp d : ByteArray) : TransferChecked.finish inp d = Move.finish (amount inp) inp d := rfl

theorem spec_accepts (inp : ByteArray)
    (sS : rd .b1 inp 204 = 1) (sD : rd .b1 inp 21132 = 1)
    (funds : ¬ rd .b8 inp 160 < amount inp)
    (mSD : key inp 96 = key inp 21024) (mM : key inp 10520 = key inp 96)
    (mI : rd .b1 inp 10645 = 1) (mDec : decimals inp = rd .b1 inp 10644)
    (nd : ¬ (rd .b1 inp 168 = 1 ∧ key inp 172 = key inp 31448))
    (own : key inp 128 = key inp 31448) (nm : ¬ isMultisig inp) (sg : rd .b1 inp 31441 = 1) :
    transferCheckedSpec inp = TransferChecked.finish inp inp := by
  have c2 : ¬ (rd .b1 inp 204 > 2) := by
    rw [sS]
    decide
  have c3 : ¬ (rd .b1 inp 204 = 0) := by
    rw [sS]
    decide
  have c4 : ¬ (rd .b1 inp 21132 > 2) := by
    rw [sD]
    decide
  have c5 : ¬ (rd .b1 inp 21132 = 0) := by
    rw [sD]
    decide
  have c6 : ¬ (rd .b1 inp 204 = 2) := by
    rw [sS]
    decide
  have c7 : ¬ (rd .b1 inp 21132 = 2) := by
    rw [sD]
    decide
  have c9 : ¬ (key inp 96 ≠ key inp 21024) := fun h => h mSD
  have c10 : ¬ (key inp 10520 ≠ key inp 96) := fun h => h mM
  have c11 : ¬ (rd .b1 inp 10645 ≠ 1) := fun h => h mI
  have c12 : ¬ (decimals inp ≠ rd .b1 inp 10644) := fun h => h mDec
  have c14 : ¬ (key inp 128 ≠ key inp 31448) := fun h => h own
  have c15 : ¬ (rd .b1 inp 31441 = 0) := by
    rw [sg]
    decide
  unfold transferCheckedSpec
  rw [if_neg c2, if_neg c3, if_neg c4, if_neg c5, if_neg c6, if_neg c7, if_neg funds, if_neg c9, if_neg c10,
    if_neg c11, if_neg c12, if_neg nd]
  unfold ownerPath
  rw [if_neg c14]
  unfold withAuthority
  rw [if_neg nm, if_neg c15]

theorem region_accepts (c : Chain) (kS kM kD kA : Pubkey) (signers : List Pubkey) (ix inp : ByteArray)
    (amt : UInt64) (dec : UInt8)
    (S : JoinFour.Serialized c kS kM kD kA signers inp) (M : JoinFour.SerializedIx c kM kA signers ix inp)
    (facts : SplTransferFacts (c.acctOrEmpty kS) (c.acctOrEmpty kM) (c.acctOrEmpty kD) kM kA amt dec)
    (tag01 : (c.acctOrEmpty kS).splDelegateOpt = 0 ∨ (c.acctOrEmpty kS).splDelegateOpt = 1)
    (hsig : kA ∈ signers)
    (notMs : (c.acctOrEmpty kA).data.size = 355 →
      (c.acctOrEmpty kA).owner ≠ splTokenProgId ∧ (c.acctOrEmpty kA).owner ≠ splToken2022ProgId)
    (ixSize : ix.size = 10) (ixAmt : byteArrayReadU64 ix 1 = amt) (ixDec : byteArrayRead ix 9 = dec) :
    transferCheckedSpec inp = Move.finish amt inp inp ∧ rd .b1 inp 205 ≠ 1 ∧ key inp 48 = TOKEN ∧
      key inp 20976 = TOKEN := by
  have hS := S.src
  have hD := S.dst
  have sizeM : (c.acctOrEmpty kM).data.size = 82 := facts.mintSize
  have hP := M.padEq

  have eAmt : amount inp = amt := by
    have h : byteArrayReadU64 ix 1 = rd .b8 inp (padOf (c.acctOrEmpty kA).data.size + 41784 + 1) :=
      ix_r64 M.ixByte 1 (by omega)
    have e : padOf (c.acctOrEmpty kA).data.size + 41784 + 1 = padOf (c.acctOrEmpty kA).data.size + 41785 := by
      omega
    rw [e] at h
    show rd .b8 inp ((pad inp).toNat + 41785) = amt
    rw [hP, ← h]
    exact ixAmt
  have eDec : decimals inp = rd .b1 inp 10644 := by
    have h1 : byteArrayRead ix 9 = inp.get! (padOf (c.acctOrEmpty kA).data.size + 41784 + 9) :=
      M.ixByte 9 (by omega)
    have e : padOf (c.acctOrEmpty kA).data.size + 41784 + 9 = padOf (c.acctOrEmpty kA).data.size + 41793 := by
      omega
    rw [e] at h1
    have h2 : inp.get! 10644 = byteArrayRead (c.acctOrEmpty kM).data 44 := S.mint.byte 44 (by omega)
    have h3 : byteArrayRead (c.acctOrEmpty kM).data 44 = dec := facts.mintDecimals
    show (inp.get! ((pad inp).toNat + 41793)).toUInt64 = (inp.get! 10644).toUInt64
    rw [hP, ← h1, h2, ixDec, h3]

  have sS : rd .b1 inp 204 = 1 := by
    have h : byteArrayRead (c.acctOrEmpty kS).data 108 = inp.get! 204 := hS.byte 108 (by omega)
    have h1 : byteArrayRead (c.acctOrEmpty kS).data 108 = 1 := facts.srcInit
    show (inp.get! 204).toUInt64 = 1
    rw [← h, h1] <;> rfl
  have sD : rd .b1 inp 21132 = 1 := by
    have h : byteArrayRead (c.acctOrEmpty kD).data 108 = inp.get! 21132 := hD.byte 108 (by omega)
    have h1 : byteArrayRead (c.acctOrEmpty kD).data 108 = 1 := facts.dstInit
    show (inp.get! 21132).toUInt64 = 1
    rw [← h, h1] <;> rfl

  have funds : ¬ rd .b8 inp 160 < amount inp := by
    have h : (c.acctOrEmpty kS).splAmount = rd .b8 inp 160 := hS.r64 64 (by omega)
    rw [eAmt, ← h]
    exact UInt64.not_lt.mpr (UInt64.le_iff_toNat_le.mpr facts.debit)

  have pS : pk inp 96 = kM :=
    (show (c.acctOrEmpty kS).splMint = pk inp 96 from hS.pubkey 0 (by omega)).symm.trans facts.srcMint
  have pD : pk inp 21024 = kM :=
    (show (c.acctOrEmpty kD).splMint = pk inp 21024 from hD.pubkey 0 (by omega)).symm.trans facts.dstMint
  have mSD : key inp 96 = key inp 21024 := key_of_pk (pS.trans pD.symm)
  have mM : key inp 10520 = key inp 96 := key_of_pk (M.mintKey.trans pS.symm)
  have mI : rd .b1 inp 10645 = 1 := by
    have h : inp.get! 10645 = byteArrayRead (c.acctOrEmpty kM).data 45 := S.mint.byte 45 (by omega)
    have h1 : byteArrayRead (c.acctOrEmpty kM).data 45 = 1 := facts.mintInit
    show (inp.get! 10645).toUInt64 = 1
    rw [h, h1] <;> rfl

  have nd : ¬ (rd .b1 inp 168 = 1 ∧ key inp 172 = key inp 31448) := by
    intro hboth
    obtain ⟨h1, h2⟩ := hboth
    rcases facts.noMatchingDelegate with hn | hn
    · rcases tag01 with h0 | h0
      · have h0' : byteArrayReadU32 (c.acctOrEmpty kS).data 72 = 0 := h0
        have hb : byteArrayRead (c.acctOrEmpty kS).data 72 = 0 := byte_zero_of_u32 _ 72 h0'
        have hg : byteArrayRead (c.acctOrEmpty kS).data 72 = inp.get! 168 := hS.byte 72 (by omega)
        have h1' : (inp.get! 168).toUInt64 = 1 := h1
        rw [← hg, hb] at h1'
        exact absurd h1' (by decide)
      · exact hn h0
    · have hd : (c.acctOrEmpty kS).splDelegate = pk inp 172 := hS.pubkey 76 (by omega)
      exact hn ((hd.trans (pk_of_key h2)).trans M.authKey)

  have pO : pk inp 128 = kA :=
    (show (c.acctOrEmpty kS).splOwner = pk inp 128 from hS.pubkey 32 (by omega)).symm.trans facts.srcAuthority
  have own : key inp 128 = key inp 31448 := key_of_pk (pO.trans M.authKey.symm)
  have nm : ¬ isMultisig inp := by
    intro h
    have h' : rd .b8 inp 31520 = 355 ∧ (key inp 31480 = TOKEN22 ∨ key inp 31480 = TOKEN) := h
    obtain ⟨h355, hk⟩ := h'
    have hsz : (c.acctOrEmpty kA).data.size = 355 := by
      have h1 := S.authSize
      rw [M.authKey, h355] at h1
      exact h1
    have ho : (c.acctOrEmpty kA).owner = pk inp 31480 := by
      have h2 := S.authOwner
      rw [M.authKey] at h2
      exact h2
    obtain ⟨n1, n2⟩ := notMs hsz
    rcases hk with hk | hk
    · exact n2 (ho.trans (pk_token22 hk))
    · exact n1 (ho.trans (pk_token hk))
  have sg : rd .b1 inp 31441 = 1 := by
    have hc : signers.contains kA = true := List.contains_iff_mem.mpr hsig
    show (inp.get! 31441).toUInt64 = 1
    rw [M.signer, if_pos hc] <;> rfl

  have n205 : rd .b1 inp 205 ≠ 1 := by
    have h0 : byteArrayReadU32 (c.acctOrEmpty kS).data 109 = 0 := facts.srcNative
    have hb : byteArrayRead (c.acctOrEmpty kS).data 109 = 0 := byte_zero_of_u32 _ 109 h0
    have hg : byteArrayRead (c.acctOrEmpty kS).data 109 = inp.get! 205 := hS.byte 109 (by omega)
    intro h1
    have h1' : (inp.get! 205).toUInt64 = 1 := h1
    rw [← hg, hb] at h1'
    exact absurd h1' (by decide)

  have kSo : key inp 48 = TOKEN := key_token (hS.owner.symm.trans facts.srcOwner)
  have kDo : key inp 20976 = TOKEN := key_token (hD.owner.symm.trans facts.dstOwner)
  exact ⟨((spec_accepts inp sS sD funds mSD mM mI eDec nd own nm sg).trans (finish_eq inp inp)).trans
    (congrArg (fun a => Move.finish a inp inp) eAmt), n205, kSo, kDo⟩

structure PaidBy (c c' : Chain) (kS kM kD kA : Pubkey) (amt : UInt64) : Prop where
  src : AmountOnly (c.acctOrEmpty kS) (c'.acctOrEmpty kS)
  debit : (c'.acctOrEmpty kS).splAmount.toNat + amt.toNat = (c.acctOrEmpty kS).splAmount.toNat
  dst : AmountOnly (c.acctOrEmpty kD) (c'.acctOrEmpty kD)
  credit : (c'.acctOrEmpty kD).splAmount.toNat = (c.acctOrEmpty kD).splAmount.toNat + amt.toNat
  mint : (c'.acctOrEmpty kM).owner = (c.acctOrEmpty kM).owner ∧
    (c'.acctOrEmpty kM).lamports = (c.acctOrEmpty kM).lamports ∧ (c'.acctOrEmpty kM).data = (c.acctOrEmpty kM).data
  auth : (c'.acctOrEmpty kA).owner = (c.acctOrEmpty kA).owner ∧
    (c'.acctOrEmpty kA).lamports = (c.acctOrEmpty kA).lamports ∧ (c'.acctOrEmpty kA).data = (c.acctOrEmpty kA).data
  others : ∀ k, k ≠ kS → k ≠ kM → k ≠ kD → k ≠ kA → c'.accts k = c.accts k

theorem paid_of_region (c : Chain) (kS kM kD kA : Pubkey) (wM wA : Bool) (signers : List Pubkey) (amt : UInt64)
    (n : Nat) (inp d : ByteArray) (hn : 31528 + (c.acctOrEmpty kA).data.size ≤ n)
    (hSM : kS ≠ kM) (hSD : kS ≠ kD) (hMD : kM ≠ kD) (hSA : kS ≠ kA) (hMA : kM ≠ kA) (hDA : kD ≠ kA)
    (S : JoinFour.Serialized c kS kM kD kA signers inp) (sizeM : (c.acctOrEmpty kM).data.size = 82)
    (sizeA : (c.acctOrEmpty kA).data.size ≤ 10485760)
    (debit : amt.toNat ≤ (c.acctOrEmpty kS).splAmount.toNat)
    (credit : (c.acctOrEmpty kD).splAmount.toNat + amt.toNat < 2 ^ 64)
    (P1 : rd .b8 d 160 = rd .b8 inp 160 - amt) (P2 : rd .b8 d 21088 = rd .b8 inp 21088 + amt)
    (P3 : ∀ j, (j < 160 ∨ 168 ≤ j) → (j < 21088 ∨ 21096 ≤ j) → d.get! j = inp.get! j)
    (sPost : SvmState) (hpost : Agree sPost d n) :
    PaidBy c (commitIx c (fourMetas kS kM kD kA wM wA) signers sPost) kS kM kD kA amt := by
  have lS : rd .b8 d 88 = 165 :=
    (r64_congr d inp 88 (fun i h1 h2 => P3 i (by omega) (by omega))).trans S.lenS
  have lD : rd .b8 d 21016 = 165 :=
    (r64_congr d inp 21016 (fun i h1 h2 => P3 i (by omega) (by omega))).trans S.lenD
  obtain ⟨eS, eM, eD, eA, hcommit⟩ :=
    commit_four c kS kM kD kA wM wA signers sPost hSM hSD hMD hSA hMA hDA S.src.size sizeM S.dst.size
  have hBS : At d 48 80 96 (readChainAcctFromSlot sPost kS (ACC_MEM_LO + UInt64.ofNat 8) eS) :=
    at_post (o := 8) hpost (by omega) lS kS eS
  have hBD : At d 20976 21008 21024 (readChainAcctFromSlot sPost kD (ACC_MEM_LO + UInt64.ofNat 20936) eD) :=
    at_post (o := 20936) hpost (by omega) lD kD eD

  have nSA : ¬ ((wA && kS == kA) = true) := by
    intro e
    rw [Bool.and_eq_true] at e
    exact hSA (eq_of_beq e.2)
  have nDA : ¬ ((wA && kD == kA) = true) := by
    intro e
    rw [Bool.and_eq_true] at e
    exact hDA (eq_of_beq e.2)
  have nMA : ¬ ((wA && kM == kA) = true) := by
    intro e
    rw [Bool.and_eq_true] at e
    exact hMA (eq_of_beq e.2)
  have nSD : ¬ ((kS == kD) = true) := fun e => hSD (eq_of_beq e)
  have nSM : ¬ ((wM && kS == kM) = true) := by
    intro e
    rw [Bool.and_eq_true] at e
    exact hSM (eq_of_beq e.2)
  have nMD : ¬ ((kM == kD) = true) := fun e => hMD (eq_of_beq e)
  have nMS : ¬ ((kM == kS) = true) := fun e => hSM (eq_of_beq e).symm
  have nAD : ¬ ((kA == kD) = true) := fun e => hDA (eq_of_beq e).symm
  have nAM : ¬ ((wM && kA == kM) = true) := by
    intro e
    rw [Bool.and_eq_true] at e
    exact hMA (eq_of_beq e.2).symm
  have nAS : ¬ ((kA == kS) = true) := fun e => hSA (eq_of_beq e).symm

  have aS : (commitIx c (fourMetas kS kM kD kA wM wA) signers sPost).acctOrEmpty kS =
      readChainAcctFromSlot sPost kS (ACC_MEM_LO + UInt64.ofNat 8) eS := by
    apply acctOrEmpty_some
    rw [hcommit kS, if_neg nSA, if_neg nSD, if_neg nSM, if_pos (beq_self_eq_true kS)]
  have aD : (commitIx c (fourMetas kS kM kD kA wM wA) signers sPost).acctOrEmpty kD =
      readChainAcctFromSlot sPost kD (ACC_MEM_LO + UInt64.ofNat 20936) eD := by
    apply acctOrEmpty_some
    rw [hcommit kD, if_neg nDA, if_pos (beq_self_eq_true kD)]
  have aM : (commitIx c (fourMetas kS kM kD kA wM wA) signers sPost).accts kM =
      if wM && kM == kM then some (readChainAcctFromSlot sPost kM (ACC_MEM_LO + UInt64.ofNat 10512) eM)
      else c.accts kM := by
    rw [hcommit kM, if_neg nMA, if_neg nMD, if_neg nMS]
  have aA : (commitIx c (fourMetas kS kM kD kA wM wA) signers sPost).accts kA =
      if wA && kA == kA then some (readChainAcctFromSlot sPost kA (ACC_MEM_LO + UInt64.ofNat 31440) eA)
      else c.accts kA := by
    rw [hcommit kA, if_neg nAD, if_neg nAM, if_neg nAS]

  have src : AmountOnly (c.acctOrEmpty kS)
      ((commitIx c (fourMetas kS kM kD kA wM wA) signers sPost).acctOrEmpty kS) := by
    rw [aS]
    exact amount_only S.src hBS (pk_congr d inp 48 (fun i h1 h2 => P3 i (by omega) (by omega)))
      (r64_congr d inp 80 (fun i h1 h2 => P3 i (by omega) (by omega)))
      (fun i hi h => P3 (96 + i) (by omega) (by omega))
  have deb : ((commitIx c (fourMetas kS kM kD kA wM wA) signers sPost).acctOrEmpty kS).splAmount.toNat +
      amt.toNat = (c.acctOrEmpty kS).splAmount.toNat := by
    have e1 : (readChainAcctFromSlot sPost kS (ACC_MEM_LO + UInt64.ofNat 8) eS).splAmount = rd .b8 d 160 :=
      hBS.r64 64 (by omega)
    have e0 : (c.acctOrEmpty kS).splAmount = rd .b8 inp 160 := S.src.r64 64 (by omega)
    have e : (readChainAcctFromSlot sPost kS (ACC_MEM_LO + UInt64.ofNat 8) eS).splAmount =
        (c.acctOrEmpty kS).splAmount - amt := by
      rw [e1, P1, ← e0]
    have hle : amt ≤ (c.acctOrEmpty kS).splAmount := UInt64.le_iff_toNat_le.mpr debit
    have hnat := congrArg UInt64.toNat e
    rw [UInt64.toNat_sub_of_le _ _ hle] at hnat
    rw [aS, hnat]
    omega

  have dst : AmountOnly (c.acctOrEmpty kD)
      ((commitIx c (fourMetas kS kM kD kA wM wA) signers sPost).acctOrEmpty kD) := by
    rw [aD]
    exact amount_only S.dst hBD (pk_congr d inp 20976 (fun i h1 h2 => P3 i (by omega) (by omega)))
      (r64_congr d inp 21008 (fun i h1 h2 => P3 i (by omega) (by omega)))
      (fun i hi h => P3 (21024 + i) (by omega) (by omega))
  have cre : ((commitIx c (fourMetas kS kM kD kA wM wA) signers sPost).acctOrEmpty kD).splAmount.toNat =
      (c.acctOrEmpty kD).splAmount.toNat + amt.toNat := by
    have e1 : (readChainAcctFromSlot sPost kD (ACC_MEM_LO + UInt64.ofNat 20936) eD).splAmount = rd .b8 d 21088 :=
      hBD.r64 64 (by omega)
    have e0 : (c.acctOrEmpty kD).splAmount = rd .b8 inp 21088 := S.dst.r64 64 (by omega)
    have e : (readChainAcctFromSlot sPost kD (ACC_MEM_LO + UInt64.ofNat 20936) eD).splAmount =
        (c.acctOrEmpty kD).splAmount + amt := by
      rw [e1, P2, ← e0]
    have hnat := congrArg UInt64.toNat e
    rw [add_toNat _ _ credit] at hnat
    rw [aD]
    exact hnat

  have mint : ((commitIx c (fourMetas kS kM kD kA wM wA) signers sPost).acctOrEmpty kM).owner =
        (c.acctOrEmpty kM).owner ∧
      ((commitIx c (fourMetas kS kM kD kA wM wA) signers sPost).acctOrEmpty kM).lamports =
        (c.acctOrEmpty kM).lamports ∧
      ((commitIx c (fourMetas kS kM kD kA wM wA) signers sPost).acctOrEmpty kM).data =
        (c.acctOrEmpty kM).data := by
    by_cases hw : (wM && kM == kM) = true
    · have hsome : (commitIx c (fourMetas kS kM kD kA wM wA) signers sPost).acctOrEmpty kM =
          readChainAcctFromSlot sPost kM (ACC_MEM_LO + UInt64.ofNat 10512) eM := by
        apply acctOrEmpty_some
        rw [aM, if_pos hw]
      rw [hsome]
      exact Join.slot_keep hpost S.mint (by omega) (by omega) (fun i h1 h2 => P3 i (by omega) (by omega)) kM eM
    · have hsame : (commitIx c (fourMetas kS kM kD kA wM wA) signers sPost).acctOrEmpty kM =
          c.acctOrEmpty kM := by
        apply acctOrEmpty_congr
        rw [aM, if_neg hw]
      rw [hsame]
      exact ⟨rfl, rfl, rfl⟩

  have auth : ((commitIx c (fourMetas kS kM kD kA wM wA) signers sPost).acctOrEmpty kA).owner =
        (c.acctOrEmpty kA).owner ∧
      ((commitIx c (fourMetas kS kM kD kA wM wA) signers sPost).acctOrEmpty kA).lamports =
        (c.acctOrEmpty kA).lamports ∧
      ((commitIx c (fourMetas kS kM kD kA wM wA) signers sPost).acctOrEmpty kA).data =
        (c.acctOrEmpty kA).data := by
    by_cases hw : (wA && kA == kA) = true
    · have hsome : (commitIx c (fourMetas kS kM kD kA wM wA) signers sPost).acctOrEmpty kA =
          readChainAcctFromSlot sPost kA (ACC_MEM_LO + UInt64.ofNat 31440) eA := by
        apply acctOrEmpty_some
        rw [aA, if_pos hw]
      rw [hsome]
      exact Join.slot_keep hpost S.auth (by omega) (by omega) (fun i h1 h2 => P3 i (by omega) (by omega)) kA eA
    · have hsame : (commitIx c (fourMetas kS kM kD kA wM wA) signers sPost).acctOrEmpty kA =
          c.acctOrEmpty kA := by
        apply acctOrEmpty_congr
        rw [aA, if_neg hw]
      rw [hsame]
      exact ⟨rfl, rfl, rfl⟩

  have others : ∀ k, k ≠ kS → k ≠ kM → k ≠ kD → k ≠ kA →
      (commitIx c (fourMetas kS kM kD kA wM wA) signers sPost).accts k = c.accts k := by
    intro k h1 h2 h3 h4
    have n4 : ¬ ((wA && k == kA) = true) := by
      intro e
      rw [Bool.and_eq_true] at e
      exact h4 (eq_of_beq e.2)
    have n3 : ¬ ((k == kD) = true) := fun e => h3 (eq_of_beq e)
    have n2 : ¬ ((wM && k == kM) = true) := by
      intro e
      rw [Bool.and_eq_true] at e
      exact h2 (eq_of_beq e.2)
    have n1 : ¬ ((k == kS) = true) := fun e => h1 (eq_of_beq e)
    rw [hcommit k, if_neg n4, if_neg n3, if_neg n2, if_neg n1]
  exact ⟨src, deb, dst, cre, mint, auth, others⟩

theorem four_accounts_works (sys : SyscallHandler) (m : GuestMem) (cu : Int64) (stk : ByteArray) (fp : Nat)
    (x0 x2 x3 x4 x5 x6 x7 x8 x9 x10 : UInt64)
    (c : Chain) (kS kM kD kA : Pubkey) (wM wA : Bool) (signers : List Pubkey) (ix : ByteArray)
    (amt : UInt64) (dec : UInt8)
    (hSM : kS ≠ kM) (hSD : kS ≠ kD) (hMD : kM ≠ kD) (hSA : kS ≠ kA) (hMA : kM ≠ kA) (hDA : kD ≠ kA)
    (facts : SplTransferFacts (c.acctOrEmpty kS) (c.acctOrEmpty kM) (c.acctOrEmpty kD) kM kA amt dec)
    (tag01 : (c.acctOrEmpty kS).splDelegateOpt = 0 ∨ (c.acctOrEmpty kS).splDelegateOpt = 1)
    (hsig : kA ∈ signers)
    (sizeA : (c.acctOrEmpty kA).data.size ≤ 10485760)
    (notMs : (c.acctOrEmpty kA).data.size = 355 →
      (c.acctOrEmpty kA).owner ≠ splTokenProgId ∧ (c.acctOrEmpty kA).owner ≠ splToken2022ProgId)
    (ixSize : ix.size = 10) (ixTag : byteArrayRead ix 0 = 12) (ixAmt : byteArrayReadU64 ix 1 = amt)
    (ixDec : byteArrayRead ix 9 = dec)
    (L : Layout m (fourRegion c kS kM kD kA wM wA signers ix)) (F : Frame m stk x10 fp)
    (hc : (153 : Int) ≤ cu.toInt) :
    ∃ prog o d, load elf = .ok prog ∧ prog.entryPc = 225 ∧
      Reaches prog sys (mkSt x0 0x400000000 x2 x3 x4 x5 x6 x7 x8 x9 x10 225 cu #[] m) o ∧
      view o = .ok 0 d ∧
      ∀ sPost : SvmState,
        (∀ i, i < padOf (c.acctOrEmpty kA).data.size + 41816 + ix.size →
          sPost.mem (ACC_MEM_LO + UInt64.ofNat i) = d.get! i) →
        PaidBy c (commitIx c (fourMetas kS kM kD kA wM wA) signers sPost) kS kM kD kA amt := by
  obtain ⟨S, M⟩ := serialized_four_both c kS kM kD kA wM wA signers ix hSM hSD hMD hSA hMA hDA facts.srcSize
    facts.mintSize facts.dstSize sizeA (by omega) (by omega) ixTag
  have hsz : (fourRegion c kS kM kD kA wM wA signers ix).size =
      padOf (c.acctOrEmpty kA).data.size + 41816 + ix.size := region_size _ _
  have hPge : (c.acctOrEmpty kA).data.size ≤ padOf (c.acctOrEmpty kA).data.size := by
    unfold padOf
    omega
  obtain ⟨hspec, n205, kSo, kDo⟩ := region_accepts c kS kM kD kA signers ix
    (fourRegion c kS kM kD kA wM wA signers ix) amt dec S M facts tag01 hsig notMs ixSize ixAmt ixDec
  obtain ⟨p, o, hp, he, hr, hv⟩ :=
    transfer_checked_on_mainnet sys m (fourRegion c kS kM kD kA wM wA signers ix) cu stk fp
      x0 x2 x3 x4 x5 x6 x7 x8 x9 x10 L F hc S.guard
  obtain ⟨d, hfin, P1, P2, P3⟩ :=
    finish_plain amt (fourRegion c kS kM kD kA wM wA signers ix) (by omega) n205 kSo kDo
  exact ⟨p, o, d, hp, he, hr, hv.trans (hspec.trans hfin), fun sPost hpost =>
    paid_of_region c kS kM kD kA wM wA signers amt (padOf (c.acctOrEmpty kA).data.size + 41816 + ix.size)
      (fourRegion c kS kM kD kA wM wA signers ix) d (by omega) hSM hSD hMD hSA hMA hDA S facts.mintSize sizeA
      facts.debit facts.credit P1 P2 P3 sPost hpost⟩

theorem four_accounts_transferred (sys : SyscallHandler) (m : GuestMem) (cu : Int64) (stk : ByteArray) (fp : Nat)
    (x0 x2 x3 x4 x5 x6 x7 x8 x9 x10 : UInt64)
    (c : Chain) (kS kM kD kA : Pubkey) (wM wA : Bool) (signers : List Pubkey) (ix : ByteArray)
    (amt : UInt64) (dec : UInt8)
    (hSM : kS ≠ kM) (hSD : kS ≠ kD) (hMD : kM ≠ kD) (hSA : kS ≠ kA) (hMA : kM ≠ kA) (hDA : kD ≠ kA)
    (facts : SplTransferFacts (c.acctOrEmpty kS) (c.acctOrEmpty kM) (c.acctOrEmpty kD) kM kA amt dec)
    (tag01 : (c.acctOrEmpty kS).splDelegateOpt = 0 ∨ (c.acctOrEmpty kS).splDelegateOpt = 1)
    (hsig : kA ∈ signers)
    (sizeA : (c.acctOrEmpty kA).data.size ≤ 10485760)
    (notMs : (c.acctOrEmpty kA).data.size = 355 →
      (c.acctOrEmpty kA).owner ≠ splTokenProgId ∧ (c.acctOrEmpty kA).owner ≠ splToken2022ProgId)
    (ixSize : ix.size = 10) (ixTag : byteArrayRead ix 0 = 12) (ixAmt : byteArrayReadU64 ix 1 = amt)
    (ixDec : byteArrayRead ix 9 = dec)
    (L : Layout m (fourRegion c kS kM kD kA wM wA signers ix)) (F : Frame m stk x10 fp)
    (hc : (153 : Int) ≤ cu.toInt) :
    ∃ prog o d, load elf = .ok prog ∧ prog.entryPc = 225 ∧
      Reaches prog sys (mkSt x0 0x400000000 x2 x3 x4 x5 x6 x7 x8 x9 x10 225 cu #[] m) o ∧
      view o = .ok 0 d ∧
      ∀ sPost : SvmState,
        (∀ i, i < padOf (c.acctOrEmpty kA).data.size + 41816 + ix.size →
          sPost.mem (ACC_MEM_LO + UInt64.ofNat i) = d.get! i) →
        Transferred c (commitIx c (fourMetas kS kM kD kA wM wA) signers sPost) kM kS kD kA amt := by
  obtain ⟨prog, o, d, hl, he, hr, hv, hp⟩ :=
    four_accounts_works sys m cu stk fp x0 x2 x3 x4 x5 x6 x7 x8 x9 x10 c kS kM kD kA wM wA signers ix amt dec
      hSM hSD hMD hSA hMA hDA facts tag01 hsig sizeA notMs ixSize ixTag ixAmt ixDec L F hc
  refine ⟨prog, o, d, hl, he, hr, hv, fun sPost hpost => ?_⟩
  have P := hp sPost hpost
  exact transferred_of facts P.src P.debit P.dst P.credit

end Bytes.WorksFour
