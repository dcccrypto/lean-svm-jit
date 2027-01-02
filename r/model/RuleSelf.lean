import Rule
import Bytes.TransferCheckedSelfFacts

open LeanSvmJit.Sbpf Bytes Bytes.Token Bytes.Move Bytes.TransferCheckedSelf Bytes.Rule
open LeanSVM.Verify (ChainAcct Pubkey byteArrayRead byteArrayReadU32 byteArrayReadU64 byteArrayReadPubkey
  splTokenProgId splToken2022ProgId systemProgId incineratorId IsLiveSplAccount IsLiveSplMint MultisigShaped
  Authorizes TokenKept TokenAccountRule TokenProgramRule Chain)

namespace Bytes.RuleSelf

set_option maxRecDepth 65536

theorem kept_dst {a : UInt64} {inp d : ByteArray} (F : Facts a inp d) {aD bD : ChainAcct}
    (hA : At inp 20976 21008 21024 aD) (hB : At d 20976 21008 21024 bD)
    (look : Pubkey → ChainAcct) (rentMin : Nat) (signers : List Pubkey)
    (noWrap : (rd .b8 inp 21088).toNat + a.toNat < 2 ^ 64)
    (lamNoWrap : rd .b1 inp 205 = 1 → (rd .b8 inp 21008).toNat + a.toNat < 2 ^ 64)
    (nat : aD.splIsNative ≠ 0 → rd .b1 inp 205 ≠ 1 → a = 0)
    (live : IsLiveSplAccount aD) : TokenKept look rentMin signers aD bD := by
  have unch : ∀ i, i < 165 → (i < 64 ∨ 72 ≤ i) → byteArrayRead bD.data i = byteArrayRead aD.data i := by
    intro i hi h
    rw [hB.byte i hi, hA.byte i hi]
    exact F.get (21024 + i) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hown : bD.owner = aD.owner := by
    rw [hB.owner, hA.owner]
    exact pk_congr d inp 20976 (fun i h1 h2 => F.get i (by omega) (by omega) (by omega) (by omega) (by omega))
  have hstate : bD.splState = aD.splState := unch 108 (by omega) (by omega)
  have eA : aD.splAmount = rd .b8 inp 21088 := hA.r64 64 (by omega)
  have eB : bD.splAmount = rd .b8 d 21088 := hB.r64 64 (by omega)
  have lA : aD.lamports = rd .b8 inp 21008 := hA.lamports
  have lB : bD.lamports = rd .b8 d 21008 := hB.lamports
  obtain ⟨ho, _, hst⟩ := live
  have hamt : aD.splAmount.toNat ≤ bD.splAmount.toNat := by
    rw [eA, eB]
    rcases F.shape with ⟨_, h1, _⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩
    · rw [h1]; exact Nat.le_refl _
    · rw [h1]; exact add_le _ _ noWrap
    · rw [h1]; exact add_le _ _ noWrap
  have hlam : aD.lamports.toNat ≤ bD.lamports.toNat := by
    rw [lA, lB]
    rcases F.shape with ⟨_, _, h2⟩ | ⟨_, h2, _⟩ | ⟨_, h2, h3⟩
    · rw [h2]; exact Nat.le_refl _
    · rw [h2]; exact Nat.le_refl _
    · rw [h2]; exact add_le _ _ (lamNoWrap h3)
  have hback : aD.splIsNative ≠ 0 → aD.splAmount.toNat + rentMin ≤ aD.lamports.toNat →
      bD.splAmount.toNat + rentMin ≤ bD.lamports.toNat := by
    intro hn hb
    rw [eA, lA] at hb
    rw [eB, lB]
    rcases F.shape with ⟨_, h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · rw [h1, h2]; exact hb
    · have hz : a.toNat = 0 := by rw [nat hn h3]; rfl
      rw [h1, h2, add_toNat _ _ noWrap]; omega
    · rw [h1, h2, add_toNat _ _ noWrap, add_toNat _ _ (lamNoWrap h3)]; omega
  exact
    { still := ⟨hown.trans ho, hB.size, by rw [hstate]; exact hst⟩
      mint := hisKey bD.data aD.data 0 (fun i _ _ => unch i (by omega) (by omega))
      owner := hisKey bD.data aD.data 32 (fun i _ _ => unch i (by omega) (by omega))
      delegateOpt := his32 bD.data aD.data 72 (fun i _ _ => unch i (by omega) (by omega))
      delegate := hisKey bD.data aD.data 76 (fun i _ _ => unch i (by omega) (by omega))
      closeOpt := his32 bD.data aD.data 129 (fun i _ _ => unch i (by omega) (by omega))
      close := hisKey bD.data aD.data 133 (fun i _ _ => unch i (by omega) (by omega))
      native := his32 bD.data aD.data 109 (fun i _ _ => unch i (by omega) (by omega))
      lamports := hlam
      state := .inl hstate
      amount := .inl hamt
      backed := hback }

theorem rule_dst {a : UInt64} {inp d : ByteArray} (F : Facts a inp d) {aD bD : ChainAcct}
    (hA : At inp 20976 21008 21024 aD) (hB : At d 20976 21008 21024 bD)
    (look : Pubkey → ChainAcct) (rentMin : Nat) (signers : List Pubkey)
    (noWrap : (rd .b8 inp 21088).toNat + a.toNat < 2 ^ 64)
    (lamNoWrap : rd .b1 inp 205 = 1 → (rd .b8 inp 21008).toNat + a.toNat < 2 ^ 64)
    (nat : aD.splIsNative ≠ 0 → rd .b1 inp 205 ≠ 1 → a = 0) :
    TokenProgramRule look rentMin signers aD (some bD) := by
  refine ⟨fun live => .inl ⟨bD, rfl, kept_dst F hA hB look rentMin signers noWrap lamNoWrap nat live⟩,
    fun hm => absurd hm (not_mint_165 hA.size), fun _ b hb hm => ?_⟩
  injection hb with hb
  subst hb
  exact absurd hm (not_mint_165 hB.size)

theorem rule_src {inp : ByteArray} (A : AuthFact inp) {aS bS : ChainAcct}
    (hA : At inp 48 80 96 aS) (hB : bS.data.size = 165)
    (look : Pubkey → ChainAcct) (rentMin : Nat) (signers : List Pubkey)
    (signed : rd .b1 inp 9 ≠ 0 → pk inp 16 ∈ signers) :
    TokenProgramRule look rentMin signers aS (some bS) := by
  have hauth : Authorizes look signers (pk inp 16) := .inl (signed A.how)
  refine ⟨fun _ => ?_, fun hm => absurd hm (not_mint_165 hA.size), fun _ b hb hm => ?_⟩
  · rcases A.who with hk | ⟨htag, hk⟩
    · refine .inr (.inl ?_)
      have e : aS.splOwner = pk inp 128 := hA.pubkey 32 (by omega)
      rw [e, pk_of_key hk]
      exact hauth
    · refine .inr (.inr (.inl ⟨?_, ?_⟩))
      · exact u32_ne_zero aS.data 72 (by rw [hA.byte 72 (by omega)]; exact byte_ne_zero htag)
      · have e : aS.splDelegate = pk inp 172 := hA.pubkey 76 (by omega)
        rw [e, pk_of_key hk]
        exact hauth
  · injection hb with hb
    subst hb
    exact absurd hm (not_mint_165 hB)

theorem hyps_of_invariant {inp d : ByteArray} {r : UInt64} (ok : transferCheckedSelfSpec inp = .ok r d)
    {aD : ChainAcct} (I : Invariant inp aD) :
    (rd .b8 inp 21088).toNat + (amount inp).toNat < 2 ^ 64 ∧
    (rd .b1 inp 205 = 1 → (rd .b8 inp 21008).toNat + (amount inp).toNat < 2 ^ 64) ∧
    (aD.splIsNative ≠ 0 → rd .b1 inp 205 ≠ 1 → amount inp = 0) := by
  have hf := funds_of_ok ok
  have hle : (amount inp).toNat ≤ (rd .b8 inp 160).toNat := by
    apply Nat.le_of_not_lt
    intro h'
    exact hf (UInt64.lt_iff_toNat_lt.mpr h')
  have h1 := I.amounts
  have h2 := I.lamports
  refine ⟨by omega, fun hn => ?_, fun hn h3 => absurd (I.tags hn) h3⟩
  have h3 := I.covered hn
  omega

theorem token_rule_of_spec {inp d : ByteArray} {r : UInt64} (hs : 21096 ≤ inp.size)
    (ok : transferCheckedSelfSpec inp = .ok r d)
    (look : Pubkey → ChainAcct) (rentMin : Nat) (signers : List Pubkey) (aS bS aD bD : ChainAcct)
    (hAS : At inp 48 80 96 aS) (hBS : At d 48 80 96 bS)
    (hAD : At inp 20976 21008 21024 aD) (hBD : At d 20976 21008 21024 bD)
    (signed : rd .b1 inp 9 ≠ 0 → pk inp 16 ∈ signers)
    (I : Invariant inp aD) :
    r = 0 ∧ TokenProgramRule look rentMin signers aS (some bS) ∧
      TokenProgramRule look rentMin signers aD (some bD) := by
  obtain ⟨noWrap, lamNoWrap, nat⟩ := hyps_of_invariant ok I
  exact ⟨(after_of_ok ok).1,
    rule_src (auth_of_ok ok) hAS hBS.size look rentMin signers signed,
    rule_dst (facts_of_after hs (after_of_ok ok).2) hAD hBD look rentMin signers noWrap lamNoWrap nat⟩

theorem token_rule_on_mainnet_of_invariant (sys : SyscallHandler) (m : GuestMem) (inp : ByteArray) (c : Int64)
    (stk : ByteArray) (fp : Nat) (x0 x2 x3 x4 x5 x6 x7 x8 x9 x10 : UInt64)
    (L : Layout m inp) (F : Frame m stk x10 fp) (hc : (218 : Int) ≤ c.toInt) (G : Guard inp)
    (look : Pubkey → ChainAcct) (rentMin : Nat) (signers : List Pubkey) (aS aD : ChainAcct)
    (hAS : At inp 48 80 96 aS) (hAD : At inp 20976 21008 21024 aD)
    (signed : rd .b1 inp 9 ≠ 0 → pk inp 16 ∈ signers)
    (I : Invariant inp aD) :
    ∃ prog o, load elf = .ok prog ∧ prog.entryPc = 225 ∧
      Reaches prog sys (mkSt x0 0x400000000 x2 x3 x4 x5 x6 x7 x8 x9 x10 225 c #[] m) o ∧
      viewS o = transferCheckedSelfSpec inp ∧
      ((∃ code custom, viewS o = .err code custom) ∨
        (∃ d, viewS o = .ok 0 d ∧ ∀ bS bD, At d 48 80 96 bS → At d 20976 21008 21024 bD →
          TokenProgramRule look rentMin signers aS (some bS) ∧
          TokenProgramRule look rentMin signers aD (some bD))) := by
  obtain ⟨p, o, hp, he, hr, hv⟩ :=
    transfer_checked_self_on_mainnet sys m inp c stk fp x0 x2 x3 x4 x5 x6 x7 x8 x9 x10 L F hc G
  have hs : 21096 ≤ inp.size := by have := G.hsz; omega
  refine ⟨p, o, hp, he, hr, hv, ?_⟩
  have hE := spec_ends inp
  rw [hv]
  cases h : transferCheckedSelfSpec inp with
  | ok r d =>
    have hr0 : r = 0 := (after_of_ok h).1
    subst hr0
    exact .inr ⟨d, rfl, fun bS bD hBS hBD =>
      (token_rule_of_spec hs h look rentMin signers aS bS aD bD hAS hBS hAD hBD signed I).2⟩
  | err code custom => exact .inl ⟨code, custom, rfl⟩
  | other pc =>
    rw [h] at hE
    cases hE

theorem token_rule_all_accounts (sys : SyscallHandler) (m : GuestMem) (inp : ByteArray) (c : Int64)
    (stk : ByteArray) (fp : Nat) (x0 x2 x3 x4 x5 x6 x7 x8 x9 x10 : UInt64)
    (L : Layout m inp) (F : Frame m stk x10 fp) (hc : (218 : Int) ≤ c.toInt) (G : Guard inp)
    (ch ch' : Chain) (rentMin : Nat) (signers : List Pubkey) (kS kD : Pubkey) (aS aD : ChainAcct)
    (hcS : ch.accts kS = some aS) (hcD : ch.accts kD = some aD)
    (hAS : At inp 48 80 96 aS) (hAD : At inp 20976 21008 21024 aD)
    (signed : rd .b1 inp 9 ≠ 0 → pk inp 16 ∈ signers)
    (I : Invariant inp aD) :
    ∃ prog o, load elf = .ok prog ∧ prog.entryPc = 225 ∧
      Reaches prog sys (mkSt x0 0x400000000 x2 x3 x4 x5 x6 x7 x8 x9 x10 225 c #[] m) o ∧
      viewS o = transferCheckedSelfSpec inp ∧
      ((∃ code custom, viewS o = .err code custom) ∨
        (∃ d, viewS o = .ok 0 d ∧ ∀ bS bD, At d 48 80 96 bS → At d 20976 21008 21024 bD →
          ch'.accts kS = some bS → ch'.accts kD = some bD →
          (∀ k, k ≠ kS → k ≠ kD → ch'.accts k = ch.accts k) →
          ∀ k, TokenProgramRule ch.acctOrEmpty rentMin signers (ch.acctOrEmpty k) (ch'.accts k))) := by
  obtain ⟨p, o, hp, he, hr, hv, h⟩ :=
    token_rule_on_mainnet_of_invariant sys m inp c stk fp x0 x2 x3 x4 x5 x6 x7 x8 x9 x10 L F hc G
      ch.acctOrEmpty rentMin signers aS aD hAS hAD signed I
  refine ⟨p, o, hp, he, hr, hv, ?_⟩
  rcases h with h | ⟨d, hd, h⟩
  · exact .inl h
  · refine .inr ⟨d, hd, fun bS bD hBS hBD hS' hD' frame k => ?_⟩
    obtain ⟨rS, rD⟩ := h bS bD hBS hBD
    by_cases e1 : k = kS
    · rw [e1, acctOrEmpty_some hcS, hS']
      exact rS
    · by_cases e2 : k = kD
      · rw [e2, acctOrEmpty_some hcD, hD']
        exact rD
      · rw [frame k e1 e2]
        cases hk : ch.accts k with
        | some a =>
          rw [acctOrEmpty_some hk]
          exact LeanSVM.Verify.TokenProgramRule.same_data rfl (Nat.le_refl _) rfl
        | none => exact rule_absent _ _ _ _ (acctOrEmpty_none_data hk)

end Bytes.RuleSelf
