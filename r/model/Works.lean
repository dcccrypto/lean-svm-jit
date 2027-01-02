import Join
import LeanSVM.Verify.ConstructiveChainAuto
import LeanSVM.Verify.TokenWords

open LeanSvmJit.Sbpf Bytes Bytes.Token Bytes.Move Bytes.TransferCheckedSelf Bytes.Rule Bytes.Join
open LeanSVM (ACC_MEM_LO SvmState)
open LeanSVM.Verify (ChainAcct Pubkey byteArrayRead byteArrayReadU32 byteArrayReadU64 byteArrayReadPubkey
  splTokenProgId Chain commitIx readChainAcctFromSlot Transferred OnlyBytes OnlyBalance IsTokenAccount)
open LeanSVM.Verify.ConstructiveChainAuto (SplTransferFacts)

namespace Bytes.Works

set_option maxRecDepth 65536

theorem key_of_pk {x y : ByteArray} {i j : Nat} (h : pk x i = pk y j) : key x i = key y j := by
  unfold pk at h
  injection h with h1 h2 h3 h4
  unfold key
  rw [h1, h2, h3, h4]

theorem key_token {x : ByteArray} {i : Nat} (h : pk x i = splTokenProgId) : key x i = TOKEN := by
  unfold pk splTokenProgId at h
  injection h with h1 h2 h3 h4
  unfold key TOKEN
  rw [h1, h2, h3, h4] <;> rfl

theorem byte_zero_of_u32 (x : ByteArray) (o : Nat) (h : byteArrayReadU32 x o = 0) : byteArrayRead x o = 0 :=
  Classical.byContradiction (fun hne => u32_ne_zero x o hne h)

theorem ix_r32 {b ix : ByteArray} {dO : Nat} (h : ∀ i, i < ix.size → byteArrayRead ix i = b.get! (dO + i))
    (i : Nat) (hi : i + 4 ≤ ix.size) : byteArrayReadU32 ix i = readU32LE b (dO + i) := by
  unfold byteArrayReadU32 readU32LE
  rw [h i (by omega), h (i + 1) (by omega), h (i + 2) (by omega), h (i + 3) (by omega)] <;> rfl

theorem ix_r64 {b ix : ByteArray} {dO : Nat} (h : ∀ i, i < ix.size → byteArrayRead ix i = b.get! (dO + i))
    (i : Nat) (hi : i + 8 ≤ ix.size) : byteArrayReadU64 ix i = rd .b8 b (dO + i) := by
  unfold byteArrayReadU64
  rw [ix_r32 h i (by omega), ix_r32 h (i + 4) (by omega)] <;> rfl

theorem moved_plain (a : UInt64) (inp : ByteArray) (hn : rd .b1 inp 205 ≠ 1) :
    moved a inp inp = writeBytesLE (writeBytesLE inp 160 .b8 (rd .b8 inp 160 - a)) 21088 .b8
      (rd .b8 (writeBytesLE inp 160 .b8 (rd .b8 inp 160 - a)) 21088 + a) := by
  obtain ⟨d1, d2, e1, e2, hm⟩ := moved_eq a inp inp
  have h205 : rd .b1 d2 205 = rd .b1 inp 205 := by
    show (d2.get! 205).toUInt64 = (inp.get! 205).toUInt64
    rw [e2, TransferChecked.g_w8 d1 21088 _ 205 (by omega), e1, TransferChecked.g_w8 inp 160 _ 205 (by omega)]
  have hne2 : rd .b1 d2 205 ≠ 1 := by
    rw [h205]
    exact hn
  rw [hm, if_pos hne2, e2, e1]

theorem finish_plain (a : UInt64) (inp : ByteArray) (hs : 21096 ≤ inp.size) (hn : rd .b1 inp 205 ≠ 1)
    (hS : key inp 48 = TOKEN) (hD : key inp 20976 = TOKEN) :
    ∃ d, finish a inp inp = .ok 0 d ∧ rd .b8 d 160 = rd .b8 inp 160 - a ∧
      rd .b8 d 21088 = rd .b8 inp 21088 + a ∧
      ∀ j, (j < 160 ∨ 168 ≤ j) → (j < 21088 ∨ 21096 ≤ j) → d.get! j = inp.get! j := by
  by_cases hz : a = 0
  · refine ⟨inp, ?_, ?_, ?_, fun _ _ _ => rfl⟩
    · unfold finish
      rw [if_pos hz, if_pos ⟨hS, hD⟩]
    · rw [hz]
      exact (UInt64.sub_zero _).symm
    · rw [hz]
      exact (UInt64.add_zero _).symm
  · refine ⟨moved a inp inp, ?_, ?_, ?_, fun j h1 h2 => ?_⟩
    · unfold finish
      rw [if_neg hz]
    · rw [moved_plain a inp hn, TransferChecked.r64_w8 _ 21088 _ 160 (by omega)]
      exact rd8_write8 inp 160 _ (by omega)
    · exact moved_amount a inp inp hs
    · rw [moved_plain a inp hn, TransferChecked.g_w8 _ 21088 _ j (by omega)]
      exact TransferChecked.g_w8 inp 160 _ j (by omega)

theorem spec_accepts (inp : ByteArray) (len : rd .b8 inp 31448 = 10)
    (sS : rd .b1 inp 204 = 1) (sD : rd .b1 inp 21132 = 1)
    (funds : ¬ rd .b8 inp 160 < amount inp)
    (mSD : key inp 96 = key inp 21024) (mM : key inp 10520 = key inp 96)
    (mI : rd .b1 inp 10645 = 1) (mDec : decimals inp = rd .b1 inp 10644)
    (nd : ¬ (rd .b1 inp 168 = 1 ∧ key inp 172 = key inp 16))
    (own : key inp 128 = key inp 16) (sg : rd .b1 inp 9 = 1) :
    transferCheckedSelfSpec inp = finish (amount inp) inp inp := by
  have c1 : ¬ (rd .b8 inp 31448 + 0xffffffffffffffff < 9) := by
    rw [len]
    decide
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
  have c14 : ¬ (key inp 128 ≠ key inp 16) := fun h => h own
  have c15 : ¬ (rd .b1 inp 9 = 0) := by
    rw [sg]
    decide
  unfold transferCheckedSelfSpec
  rw [if_neg c1, if_neg c2, if_neg c3, if_neg c4, if_neg c5, if_neg c6, if_neg c7, if_neg funds, if_neg c9,
    if_neg c10, if_neg c11, if_neg c12, if_neg nd]
  unfold ownerPath
  rw [if_neg c14]
  unfold signed
  rw [if_neg c15]

theorem region_accepts (c : Chain) (kS kM kD : Pubkey) (signers : List Pubkey) (ix inp : ByteArray)
    (amt : UInt64) (dec : UInt8)
    (S : Join.Serialized c kS kM kD signers inp) (M : SerializedIx kS kM signers ix inp)
    (facts : SplTransferFacts (c.acctOrEmpty kS) (c.acctOrEmpty kM) (c.acctOrEmpty kD) kM kS amt dec)
    (tag01 : (c.acctOrEmpty kS).splDelegateOpt = 0 ∨ (c.acctOrEmpty kS).splDelegateOpt = 1)
    (hsig : kS ∈ signers)
    (ixSize : ix.size = 10) (ixAmt : byteArrayReadU64 ix 1 = amt) (ixDec : byteArrayRead ix 9 = dec) :
    transferCheckedSelfSpec inp = finish amt inp inp ∧ rd .b1 inp 205 ≠ 1 ∧ key inp 48 = TOKEN ∧
      key inp 20976 = TOKEN := by
  have hS := S.src
  have hD := S.dst
  have sizeM : (c.acctOrEmpty kM).data.size = 82 := facts.mintSize

  have eAmt : amount inp = amt := by
    have h : byteArrayReadU64 ix 1 = rd .b8 inp 31457 := ix_r64 M.ixByte 1 (by omega)
    show rd .b8 inp 31457 = amt
    rw [← h]
    exact ixAmt
  have eDec : decimals inp = rd .b1 inp 10644 := by
    have h1 : byteArrayRead ix 9 = inp.get! 31465 := M.ixByte 9 (by omega)
    have h2 : inp.get! 10644 = byteArrayRead (c.acctOrEmpty kM).data 44 := S.mint.byte 44 (by omega)
    have h3 : byteArrayRead (c.acctOrEmpty kM).data 44 = dec := facts.mintDecimals
    show (inp.get! 31465).toUInt64 = (inp.get! 10644).toUInt64
    rw [← h1, h2, ixDec, h3]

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

  have nd : ¬ (rd .b1 inp 168 = 1 ∧ key inp 172 = key inp 16) := by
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
      exact hn ((hd.trans (pk_of_key h2)).trans M.srcKey)

  have pO : pk inp 128 = kS :=
    (show (c.acctOrEmpty kS).splOwner = pk inp 128 from hS.pubkey 32 (by omega)).symm.trans facts.srcAuthority
  have own : key inp 128 = key inp 16 := key_of_pk (pO.trans M.srcKey.symm)
  have sg : rd .b1 inp 9 = 1 := by
    have hc : signers.contains kS = true := List.contains_iff_mem.mpr hsig
    show (inp.get! 9).toUInt64 = 1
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
  have len : rd .b8 inp 31448 = 10 := by
    rw [M.ixLen, ixSize] <;> rfl
  exact ⟨(spec_accepts inp len sS sD funds mSD mM mI eDec nd own sg).trans
    (congrArg (fun a => finish a inp inp) eAmt), n205, kSo, kDo⟩

structure AmountOnly (a a' : ChainAcct) : Prop where
  owner : a'.owner = a.owner
  lamports : a'.lamports = a.lamports
  size : a'.data.size = a.data.size
  rest : ∀ i, i < 165 → (i < 64 ∨ 72 ≤ i) → byteArrayRead a'.data i = byteArrayRead a.data i

theorem amount_only {inp d : ByteArray} {oo lo dO : Nat} {a a' : ChainAcct} (hO : At inp oo lo dO a)
    (hN : At d oo lo dO a') (own : pk d oo = pk inp oo) (lam : rd .b8 d lo = rd .b8 inp lo)
    (same : ∀ i, i < 165 → (i < 64 ∨ 72 ≤ i) → d.get! (dO + i) = inp.get! (dO + i)) : AmountOnly a a' :=
  ⟨hN.owner.trans (own.trans hO.owner.symm), hN.lamports.trans (lam.trans hO.lamports.symm),
    hN.size.trans hO.size.symm, fun i hi h => (hN.byte i hi).trans ((same i hi h).trans (hO.byte i hi).symm)⟩

structure Paid (c c' : Chain) (kS kM kD : Pubkey) (amt : UInt64) : Prop where
  src : AmountOnly (c.acctOrEmpty kS) (c'.acctOrEmpty kS)
  debit : (c'.acctOrEmpty kS).splAmount.toNat + amt.toNat = (c.acctOrEmpty kS).splAmount.toNat
  dst : AmountOnly (c.acctOrEmpty kD) (c'.acctOrEmpty kD)
  credit : (c'.acctOrEmpty kD).splAmount.toNat = (c.acctOrEmpty kD).splAmount.toNat + amt.toNat
  mint : (c'.acctOrEmpty kM).owner = (c.acctOrEmpty kM).owner ∧
    (c'.acctOrEmpty kM).lamports = (c.acctOrEmpty kM).lamports ∧ (c'.acctOrEmpty kM).data = (c.acctOrEmpty kM).data
  others : ∀ k, k ≠ kS → k ≠ kM → k ≠ kD → c'.accts k = c.accts k

theorem acctOrEmpty_congr {c1 c2 : Chain} {k : Pubkey} (h : c1.accts k = c2.accts k) :
    c1.acctOrEmpty k = c2.acctOrEmpty k := by
  first
    | (unfold LeanSVM.Verify.Chain.acctOrEmpty; rw [h])
    | simp [LeanSVM.Verify.Chain.acctOrEmpty, h]

theorem paid_of_region (c : Chain) (kS kM kD : Pubkey) (wM wA : Bool) (signers : List Pubkey) (amt : UInt64)
    (n : Nat) (inp d : ByteArray) (hn : 31488 ≤ n)
    (hSM : kS ≠ kM) (hSD : kS ≠ kD) (hMD : kM ≠ kD)
    (S : Join.Serialized c kS kM kD signers inp) (sizeM : (c.acctOrEmpty kM).data.size = 82)
    (debit : amt.toNat ≤ (c.acctOrEmpty kS).splAmount.toNat)
    (credit : (c.acctOrEmpty kD).splAmount.toNat + amt.toNat < 2 ^ 64)
    (P1 : rd .b8 d 160 = rd .b8 inp 160 - amt) (P2 : rd .b8 d 21088 = rd .b8 inp 21088 + amt)
    (P3 : ∀ j, (j < 160 ∨ 168 ≤ j) → (j < 21088 ∨ 21096 ≤ j) → d.get! j = inp.get! j)
    (sPost : SvmState) (hpost : Agree sPost d n) :
    Paid c (commitIx c (payMetas kS kM kD wM wA) signers sPost) kS kM kD amt := by
  have lS : rd .b8 d 88 = 165 :=
    (TransferChecked.r64_congr d inp 88 (fun i h1 h2 => P3 i (by omega) (by omega))).trans S.guard.hq2
  have lD : rd .b8 d 21016 = 165 :=
    (TransferChecked.r64_congr d inp 21016 (fun i h1 h2 => P3 i (by omega) (by omega))).trans S.guard.hq6
  obtain ⟨eS, eM, eD, hcommit⟩ := commit_pay c kS kM kD wM wA signers sPost hSM hSD hMD S.src.size sizeM
  have hBS : At d 48 80 96 (readChainAcctFromSlot sPost kS (ACC_MEM_LO + UInt64.ofNat 8) eS) :=
    at_post (o := 8) hpost (by omega) lS kS eS
  have hBD : At d 20976 21008 21024 (readChainAcctFromSlot sPost kD (ACC_MEM_LO + UInt64.ofNat 20936) eD) :=
    at_post (o := 20936) hpost (by omega) lD kD eD

  have nSD : ¬ ((kS == kD) = true) := fun e => hSD (eq_of_beq e)
  have nSM : ¬ ((wM && kS == kM) = true) := by
    intro e
    rw [Bool.and_eq_true] at e
    exact hSM (eq_of_beq e.2)
  have nMD : ¬ ((kM == kD) = true) := fun e => hMD (eq_of_beq e)
  have nMS : ¬ ((kM == kS) = true) := fun e => hSM (eq_of_beq e).symm
  have aS : (commitIx c (payMetas kS kM kD wM wA) signers sPost).acctOrEmpty kS =
      readChainAcctFromSlot sPost kS (ACC_MEM_LO + UInt64.ofNat 8) eS := by
    apply acctOrEmpty_some
    rw [hcommit kS, if_neg nSD, if_neg nSM, if_pos (beq_self_eq_true kS)]
  have aD : (commitIx c (payMetas kS kM kD wM wA) signers sPost).acctOrEmpty kD =
      readChainAcctFromSlot sPost kD (ACC_MEM_LO + UInt64.ofNat 20936) eD := by
    apply acctOrEmpty_some
    rw [hcommit kD, if_pos (beq_self_eq_true kD)]
  have aM : (commitIx c (payMetas kS kM kD wM wA) signers sPost).accts kM =
      if wM && kM == kM then some (readChainAcctFromSlot sPost kM (ACC_MEM_LO + UInt64.ofNat 10512) eM)
      else c.accts kM := by
    rw [hcommit kM, if_neg nMD, if_neg nMS]

  have src : AmountOnly (c.acctOrEmpty kS) ((commitIx c (payMetas kS kM kD wM wA) signers sPost).acctOrEmpty kS) := by
    rw [aS]
    exact amount_only S.src hBS (pk_congr d inp 48 (fun i h1 h2 => P3 i (by omega) (by omega)))
      (TransferChecked.r64_congr d inp 80 (fun i h1 h2 => P3 i (by omega) (by omega)))
      (fun i hi h => P3 (96 + i) (by omega) (by omega))
  have deb : ((commitIx c (payMetas kS kM kD wM wA) signers sPost).acctOrEmpty kS).splAmount.toNat + amt.toNat =
      (c.acctOrEmpty kS).splAmount.toNat := by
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

  have dst : AmountOnly (c.acctOrEmpty kD) ((commitIx c (payMetas kS kM kD wM wA) signers sPost).acctOrEmpty kD) := by
    rw [aD]
    exact amount_only S.dst hBD (pk_congr d inp 20976 (fun i h1 h2 => P3 i (by omega) (by omega)))
      (TransferChecked.r64_congr d inp 21008 (fun i h1 h2 => P3 i (by omega) (by omega)))
      (fun i hi h => P3 (21024 + i) (by omega) (by omega))
  have cre : ((commitIx c (payMetas kS kM kD wM wA) signers sPost).acctOrEmpty kD).splAmount.toNat =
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

  have mint : ((commitIx c (payMetas kS kM kD wM wA) signers sPost).acctOrEmpty kM).owner = (c.acctOrEmpty kM).owner ∧
      ((commitIx c (payMetas kS kM kD wM wA) signers sPost).acctOrEmpty kM).lamports = (c.acctOrEmpty kM).lamports ∧
      ((commitIx c (payMetas kS kM kD wM wA) signers sPost).acctOrEmpty kM).data = (c.acctOrEmpty kM).data := by
    by_cases hw : (wM && kM == kM) = true
    · have hsome : (commitIx c (payMetas kS kM kD wM wA) signers sPost).acctOrEmpty kM =
          readChainAcctFromSlot sPost kM (ACC_MEM_LO + UInt64.ofNat 10512) eM := by
        apply acctOrEmpty_some
        rw [aM, if_pos hw]
      rw [hsome]
      exact Join.slot_keep hpost S.mint (by omega) (by omega) (fun i h1 h2 => P3 i (by omega) (by omega)) kM eM
    · have hsame : (commitIx c (payMetas kS kM kD wM wA) signers sPost).acctOrEmpty kM = c.acctOrEmpty kM := by
        apply acctOrEmpty_congr
        rw [aM, if_neg hw]
      rw [hsame]
      exact ⟨rfl, rfl, rfl⟩

  have others : ∀ k, k ≠ kS → k ≠ kM → k ≠ kD →
      (commitIx c (payMetas kS kM kD wM wA) signers sPost).accts k = c.accts k := by
    intro k h1 h2 h3
    have n3 : ¬ ((k == kD) = true) := fun e => h3 (eq_of_beq e)
    have n2 : ¬ ((wM && k == kM) = true) := by
      intro e
      rw [Bool.and_eq_true] at e
      exact h2 (eq_of_beq e.2)
    have n1 : ¬ ((k == kS) = true) := fun e => h1 (eq_of_beq e)
    rw [hcommit k, if_neg n3, if_neg n2, if_neg n1]
  exact ⟨src, deb, dst, cre, mint, others⟩

theorem pay_out_works (sys : SyscallHandler) (m : GuestMem) (cu : Int64) (stk : ByteArray) (fp : Nat)
    (x0 x2 x3 x4 x5 x6 x7 x8 x9 x10 : UInt64)
    (c : Chain) (kS kM kD : Pubkey) (wM wA : Bool) (signers : List Pubkey) (ix : ByteArray)
    (amt : UInt64) (dec : UInt8)
    (hSM : kS ≠ kM) (hSD : kS ≠ kD) (hMD : kM ≠ kD)
    (facts : SplTransferFacts (c.acctOrEmpty kS) (c.acctOrEmpty kM) (c.acctOrEmpty kD) kM kS amt dec)
    (tag01 : (c.acctOrEmpty kS).splDelegateOpt = 0 ∨ (c.acctOrEmpty kS).splDelegateOpt = 1)
    (hsig : kS ∈ signers)
    (ixSize : ix.size = 10) (ixTag : byteArrayRead ix 0 = 12) (ixAmt : byteArrayReadU64 ix 1 = amt)
    (ixDec : byteArrayRead ix 9 = dec)
    (L : Layout m (payRegion c kS kM kD wM wA signers ix)) (F : Frame m stk x10 fp) (hc : (218 : Int) ≤ cu.toInt) :
    ∃ prog o d, load elf = .ok prog ∧ prog.entryPc = 225 ∧
      Reaches prog sys (mkSt x0 0x400000000 x2 x3 x4 x5 x6 x7 x8 x9 x10 225 cu #[] m) o ∧
      viewS o = .ok 0 d ∧
      ∀ sPost : SvmState,
        (∀ i, i < 31488 + ix.size → sPost.mem (ACC_MEM_LO + UInt64.ofNat i) = d.get! i) →
        Paid c (commitIx c (payMetas kS kM kD wM wA) signers sPost) kS kM kD amt := by
  obtain ⟨S, M⟩ := serialized_pay_both c kS kM kD wM wA signers ix hSM hSD hMD facts.srcSize facts.mintSize
    facts.dstSize (by omega) (by omega) ixTag
  have hsz : (payRegion c kS kM kD wM wA signers ix).size = 31488 + ix.size := region_size _ _
  obtain ⟨hspec, n205, kSo, kDo⟩ := region_accepts c kS kM kD signers ix (payRegion c kS kM kD wM wA signers ix)
    amt dec S M facts tag01 hsig ixSize ixAmt ixDec
  obtain ⟨p, o, hp, he, hr, hv⟩ :=
    transfer_checked_self_on_mainnet sys m (payRegion c kS kM kD wM wA signers ix) cu stk fp
      x0 x2 x3 x4 x5 x6 x7 x8 x9 x10 L F hc S.guard
  obtain ⟨d, hfin, P1, P2, P3⟩ :=
    finish_plain amt (payRegion c kS kM kD wM wA signers ix) (by omega) n205 kSo kDo
  exact ⟨p, o, d, hp, he, hr, hv.trans (hspec.trans hfin), fun sPost hpost =>
    paid_of_region c kS kM kD wM wA signers amt (31488 + ix.size) (payRegion c kS kM kD wM wA signers ix) d
      (by omega) hSM hSD hMD S facts.mintSize facts.debit facts.credit P1 P2 P3 sPost hpost⟩

theorem only_bytes {a a' : ChainAcct} (h : AmountOnly a a') (hs : a.data.size = 165) (lo hi : Nat)
    (hlo : lo ≤ 64) (hhi : 72 ≤ hi) : OnlyBytes lo hi a a' := by
  unfold OnlyBytes
  refine ⟨h.owner, h.size, fun _ => h.lamports, fun i hi' => ?_⟩
  by_cases h165 : i < 165
  · refine h.rest i h165 ?_
    rcases hi' with q | q
    · exact Or.inl (Nat.lt_of_lt_of_le q hlo)
    · exact Or.inr (Nat.le_trans hhi q)
  · have h1 : ¬ i < a'.data.size := by
      rw [h.size, hs]
      exact h165
    have h2 : ¬ i < a.data.size := by
      rw [hs]
      exact h165
    unfold byteArrayRead
    rw [dif_neg h1, dif_neg h2]

theorem transferred_of {c c' : Chain} {kS kM kD kA : Pubkey} {amt : UInt64} {dec : UInt8}
    (facts : SplTransferFacts (c.acctOrEmpty kS) (c.acctOrEmpty kM) (c.acctOrEmpty kD) kM kA amt dec)
    (src : AmountOnly (c.acctOrEmpty kS) (c'.acctOrEmpty kS))
    (debit : (c'.acctOrEmpty kS).splAmount.toNat + amt.toNat = (c.acctOrEmpty kS).splAmount.toNat)
    (dst : AmountOnly (c.acctOrEmpty kD) (c'.acctOrEmpty kD))
    (credit : (c'.acctOrEmpty kD).splAmount.toNat = (c.acctOrEmpty kD).splAmount.toNat + amt.toNat) :
    Transferred c c' kM kS kD kA amt where
  source := by
    unfold IsTokenAccount
    exact ⟨facts.srcOwner, facts.srcSize, facts.srcMint⟩
  destination := by
    unfold IsTokenAccount
    exact ⟨facts.dstOwner, facts.dstSize, facts.dstMint⟩
  allowed := Or.inl facts.srcAuthority
  left := debit
  arrived := credit
  sourceBytes := only_bytes src facts.srcSize 64 129 (Nat.le_refl 64) (by decide)
  sourceByOwner := fun _ => only_bytes src facts.srcSize 64 72 (Nat.le_refl 64) (Nat.le_refl 72)
  destinationBytes := only_bytes dst facts.dstSize 64 72 (Nat.le_refl 64) (Nat.le_refl 72)
  wrapped := fun h => absurd facts.srcNative h
  unwrapped := fun _ => dst.lamports

theorem pay_out_transferred (sys : SyscallHandler) (m : GuestMem) (cu : Int64) (stk : ByteArray) (fp : Nat)
    (x0 x2 x3 x4 x5 x6 x7 x8 x9 x10 : UInt64)
    (c : Chain) (kS kM kD : Pubkey) (wM wA : Bool) (signers : List Pubkey) (ix : ByteArray)
    (amt : UInt64) (dec : UInt8)
    (hSM : kS ≠ kM) (hSD : kS ≠ kD) (hMD : kM ≠ kD)
    (facts : SplTransferFacts (c.acctOrEmpty kS) (c.acctOrEmpty kM) (c.acctOrEmpty kD) kM kS amt dec)
    (tag01 : (c.acctOrEmpty kS).splDelegateOpt = 0 ∨ (c.acctOrEmpty kS).splDelegateOpt = 1)
    (hsig : kS ∈ signers)
    (ixSize : ix.size = 10) (ixTag : byteArrayRead ix 0 = 12) (ixAmt : byteArrayReadU64 ix 1 = amt)
    (ixDec : byteArrayRead ix 9 = dec)
    (L : Layout m (payRegion c kS kM kD wM wA signers ix)) (F : Frame m stk x10 fp) (hc : (218 : Int) ≤ cu.toInt) :
    ∃ prog o d, load elf = .ok prog ∧ prog.entryPc = 225 ∧
      Reaches prog sys (mkSt x0 0x400000000 x2 x3 x4 x5 x6 x7 x8 x9 x10 225 cu #[] m) o ∧
      viewS o = .ok 0 d ∧
      ∀ sPost : SvmState,
        (∀ i, i < 31488 + ix.size → sPost.mem (ACC_MEM_LO + UInt64.ofNat i) = d.get! i) →
        Transferred c (commitIx c (payMetas kS kM kD wM wA) signers sPost) kM kS kD kS amt := by
  obtain ⟨prog, o, d, hl, he, hr, hv, hp⟩ :=
    pay_out_works sys m cu stk fp x0 x2 x3 x4 x5 x6 x7 x8 x9 x10 c kS kM kD wM wA signers ix amt dec
      hSM hSD hMD facts tag01 hsig ixSize ixTag ixAmt ixDec L F hc
  refine ⟨prog, o, d, hl, he, hr, hv, fun sPost hpost => ?_⟩
  have P := hp sPost hpost
  exact transferred_of facts P.src P.debit P.dst P.credit

end Bytes.Works
