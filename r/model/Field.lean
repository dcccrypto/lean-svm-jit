import JoinFour
import LeanSVM.Verify.MessageLayer

open LeanSvmJit.Sbpf Bytes Bytes.Rule Bytes.Join
open LeanSVM (ACC_MEM_LO SvmState rentExemptMinBalance)
open LeanSVM.Verify (ChainAcct Pubkey byteArrayRead splTokenProgId TokenProgramRule Chain TxAccMeta serializeTx
  commitIx CompiledIx SolanaMessage toTxAccMetas msgSigners SanitizedTx Ed25519Verifier Ed25519CryptoAssumptions
  ExternalSignersValid externalSignersValid_of_sanitizedTx IsOffCurvePda ChainDataBounded AgaveExternalIxStep)

namespace Bytes.Field

def after (s : SvmState) (d : ByteArray) (n : Nat) : SvmState :=
  { s with mem := fun a =>
      if ACC_MEM_LO.toNat ≤ a.toNat ∧ a.toNat < ACC_MEM_LO.toNat + n then d.get! (a.toNat - ACC_MEM_LO.toNat)
      else s.mem a }

theorem after_agree (s : SvmState) (d : ByteArray) (n : Nat) (hn : n < 2 ^ 40) :
    ∀ i, i < n → (after s d n).mem (ACC_MEM_LO + UInt64.ofNat i) = d.get! i := by
  intro i hi
  have hA : ACC_MEM_LO.toNat = 17179869184 := rfl
  have e1 : (UInt64.ofNat i).toNat = i := Bytes.JoinFour.ofNat_toNat i (by omega)
  have e : (ACC_MEM_LO + UInt64.ofNat i).toNat = ACC_MEM_LO.toNat + i := by
    rw [add_toNat ACC_MEM_LO (UInt64.ofNat i) (by rw [e1, hA]; omega), e1]
  have hc : ACC_MEM_LO.toNat ≤ ACC_MEM_LO.toNat + i ∧ ACC_MEM_LO.toNat + i < ACC_MEM_LO.toNat + n :=
    ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hi _⟩
  show (if ACC_MEM_LO.toNat ≤ (ACC_MEM_LO + UInt64.ofNat i).toNat ∧
      (ACC_MEM_LO + UInt64.ofNat i).toNat < ACC_MEM_LO.toNat + n then
        d.get! ((ACC_MEM_LO + UInt64.ofNat i).toNat - ACC_MEM_LO.toNat)
      else s.mem (ACC_MEM_LO + UInt64.ofNat i)) = d.get! i
  rw [e, if_pos hc, Nat.add_sub_cancel_left]

theorem size_le {c : Chain} (h : ChainDataBounded c) (k : Pubkey) : (c.acctOrEmpty k).data.size ≤ 10485760 := by
  cases hk : c.accts k with
  | some a =>
    rw [acctOrEmpty_some hk]
    exact h k a hk
  | none =>
    rw [acctOrEmpty_none_data hk]
    first
      | exact Nat.zero_le _
      | decide
      | simp

theorem step_of_rule {isOffCurve : IsOffCurvePda} {isProgPda allowedSigners : Pubkey → Prop} {c c' : Chain}
    (slotMono : c.slot.toNat ≤ c'.slot.toNat)
    (ownerRule : ∀ k a, c.accts k = some a → a.owner ≠ splTokenProgId →
      ∃ lam', a.lamports.toNat ≤ lam'.toNat ∧ c'.accts k = some { a with lamports := lam' })
    (assignZeroInit : ∀ targetProg k a', targetProg ≠ splTokenProgId →
      (c.accts k = none ∨ ∃ a, c.accts k = some a ∧ a.owner ≠ targetProg) →
      c'.accts k = some a' → a'.owner = targetProg →
      ∀ i, i < a'.data.size → byteArrayRead a'.data i = 0)
    (rule : ∃ signers : List Pubkey,
      ExternalSignersValid isOffCurve isProgPda allowedSigners signers ∧
      (∀ k, TokenProgramRule c.acctOrEmpty (rentExemptMinBalance c.rent 165) signers (c.acctOrEmpty k)
        (c'.accts k))) :
    AgaveExternalIxStep splTokenProgId isOffCurve isProgPda allowedSigners c c' :=
  ⟨slotMono, ownerRule, assignZeroInit, fun _ => rule⟩

section four

open Bytes.Token Bytes.TransferChecked Bytes.JoinFour

theorem four_accounts_field (sys : SyscallHandler) (m : GuestMem) (cu : Int64) (stk : ByteArray) (fp : Nat)
    (x0 x2 x3 x4 x5 x6 x7 x8 x9 x10 : UInt64)
    {verifySig : Ed25519Verifier} {msgBytes : ByteArray} {isOffCurve : IsOffCurvePda}
    {isProgPda allowedSigners : Pubkey → Prop}
    (c : Chain) (msg : SolanaMessage) (sigs : List ByteArray) (ix : CompiledIx)
    (hSan : SanitizedTx verifySig msgBytes c msg sigs)
    (hCrypto : Ed25519CryptoAssumptions verifySig isOffCurve allowedSigners)
    (hIn : ix ∈ msg.instructions)
    (kS kM kD kA : Pubkey) (wM wA : Bool)
    (metas : toTxAccMetas msg ix = fourMetas kS kM kD kA wM wA)
    (hSM : kS ≠ kM) (hSD : kS ≠ kD) (hMD : kM ≠ kD) (hSA : kS ≠ kA) (hMA : kM ≠ kA) (hDA : kD ≠ kA)
    (sizeS : (c.acctOrEmpty kS).data.size = 165) (sizeM : (c.acctOrEmpty kM).data.size = 82)
    (sizeD : (c.acctOrEmpty kD).data.size = 165)
    (ix10 : 10 ≤ ix.data.size) (tag : byteArrayRead ix.data 0 = 12)
    (I : ChainInvariant (c.acctOrEmpty kS) (c.acctOrEmpty kD))
    (L : Layout m (fourRegion c kS kM kD kA wM wA (msgSigners msg) ix.data)) (F : Frame m stk x10 fp)
    (hc : (153 : Int) ≤ cu.toInt) :
    ∃ prog o, load elf = .ok prog ∧ prog.entryPc = 225 ∧
      Reaches prog sys (mkSt x0 0x400000000 x2 x3 x4 x5 x6 x7 x8 x9 x10 225 cu #[] m) o ∧
      view o = transferCheckedSpec (fourRegion c kS kM kD kA wM wA (msgSigners msg) ix.data) ∧
      ((∃ code custom, view o = .err code custom) ∨
        (∃ d, view o = .ok 0 d ∧
          ∃ signers : List Pubkey,
            ExternalSignersValid isOffCurve isProgPda allowedSigners signers ∧
            (∀ k, TokenProgramRule c.acctOrEmpty (rentExemptMinBalance c.rent 165) signers (c.acctOrEmpty k)
              ((commitIx c (toTxAccMetas msg ix) (msgSigners msg)
                (after (serializeTx c (toTxAccMetas msg ix) (msgSigners msg) ix.data splTokenProgId) d
                  (padOf (c.acctOrEmpty kA).data.size + 41816 + ix.data.size))).accts k)))) := by
  have sizeA : (c.acctOrEmpty kA).data.size ≤ 10485760 := size_le hSan.chainDataBound kA
  have hData : ix.data.size ≤ 1232 := (hSan.ixsValid ix hIn).2.2.2
  have ixSmall : ix.data.size < 2 ^ 32 := by omega
  have hPle : padOf (c.acctOrEmpty kA).data.size ≤ (c.acctOrEmpty kA).data.size + 7 := by
    unfold padOf
    omega
  obtain ⟨p, o, hp, he, hr, hv, h⟩ :=
    four_accounts_join sys m cu stk fp x0 x2 x3 x4 x5 x6 x7 x8 x9 x10 c kS kM kD kA wM wA (msgSigners msg) ix.data
      (rentExemptMinBalance c.rent 165) hSM hSD hMD hSA hMA hDA sizeS sizeM sizeD sizeA ix10 ixSmall tag I L F hc
  refine ⟨p, o, hp, he, hr, hv, ?_⟩
  rcases h with h | ⟨d, hd, h⟩
  · exact .inl h
  · refine .inr ⟨d, hd, msgSigners msg, externalSignersValid_of_sanitizedTx hSan hCrypto, ?_⟩
    rw [metas]
    exact h (after (serializeTx c (fourMetas kS kM kD kA wM wA) (msgSigners msg) ix.data splTokenProgId) d
        (padOf (c.acctOrEmpty kA).data.size + 41816 + ix.data.size))
      (after_agree _ d _ (by omega))

end four

section pay

open Bytes.Token Bytes.Move Bytes.TransferCheckedSelf

theorem pay_out_field (sys : SyscallHandler) (m : GuestMem) (cu : Int64) (stk : ByteArray) (fp : Nat)
    (x0 x2 x3 x4 x5 x6 x7 x8 x9 x10 : UInt64)
    {verifySig : Ed25519Verifier} {msgBytes : ByteArray} {isOffCurve : IsOffCurvePda}
    {isProgPda allowedSigners : Pubkey → Prop}
    (c : Chain) (msg : SolanaMessage) (sigs : List ByteArray) (ix : CompiledIx)
    (hSan : SanitizedTx verifySig msgBytes c msg sigs)
    (hCrypto : Ed25519CryptoAssumptions verifySig isOffCurve allowedSigners)
    (hIn : ix ∈ msg.instructions)
    (kS kM kD : Pubkey) (wM wA : Bool)
    (metas : toTxAccMetas msg ix = payMetas kS kM kD wM wA)
    (hSM : kS ≠ kM) (hSD : kS ≠ kD) (hMD : kM ≠ kD)
    (sizeS : (c.acctOrEmpty kS).data.size = 165) (sizeM : (c.acctOrEmpty kM).data.size = 82)
    (sizeD : (c.acctOrEmpty kD).data.size = 165)
    (ix0 : 0 < ix.data.size) (tag : byteArrayRead ix.data 0 = 12)
    (I : ChainInvariant (c.acctOrEmpty kS) (c.acctOrEmpty kD))
    (L : Layout m (payRegion c kS kM kD wM wA (msgSigners msg) ix.data)) (F : Frame m stk x10 fp)
    (hc : (218 : Int) ≤ cu.toInt) :
    ∃ prog o, load elf = .ok prog ∧ prog.entryPc = 225 ∧
      Reaches prog sys (mkSt x0 0x400000000 x2 x3 x4 x5 x6 x7 x8 x9 x10 225 cu #[] m) o ∧
      viewS o = transferCheckedSelfSpec (payRegion c kS kM kD wM wA (msgSigners msg) ix.data) ∧
      ((∃ code custom, viewS o = .err code custom) ∨
        (∃ d, viewS o = .ok 0 d ∧
          ∃ signers : List Pubkey,
            ExternalSignersValid isOffCurve isProgPda allowedSigners signers ∧
            (∀ k, TokenProgramRule c.acctOrEmpty (rentExemptMinBalance c.rent 165) signers (c.acctOrEmpty k)
              ((commitIx c (toTxAccMetas msg ix) (msgSigners msg)
                (after (serializeTx c (toTxAccMetas msg ix) (msgSigners msg) ix.data splTokenProgId) d
                  (31488 + ix.data.size))).accts k)))) := by
  have hData : ix.data.size ≤ 1232 := (hSan.ixsValid ix hIn).2.2.2
  have ixSmall : ix.data.size < 2 ^ 32 := by omega
  obtain ⟨p, o, hp, he, hr, hv, h⟩ :=
    pay_out_joins sys m cu stk fp x0 x2 x3 x4 x5 x6 x7 x8 x9 x10 c kS kM kD wM wA (msgSigners msg) ix.data
      (rentExemptMinBalance c.rent 165) hSM hSD hMD sizeS sizeM sizeD ix0 ixSmall tag I L F hc
  refine ⟨p, o, hp, he, hr, hv, ?_⟩
  rcases h with h | ⟨d, hd, h⟩
  · exact .inl h
  · refine .inr ⟨d, hd, msgSigners msg, externalSignersValid_of_sanitizedTx hSan hCrypto, ?_⟩
    rw [metas]
    exact h (after (serializeTx c (payMetas kS kM kD wM wA) (msgSigners msg) ix.data splTokenProgId) d
        (31488 + ix.data.size))
      (after_agree _ d _ (by omega))

end pay

end Bytes.Field
