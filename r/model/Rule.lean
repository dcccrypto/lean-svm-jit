import LeanSVM.Verify.TokenRule
import Bytes.TransferCheckedFacts

open LeanSvmJit.Sbpf Bytes Bytes.Token Bytes.TransferChecked
open LeanSVM.Verify (ChainAcct Pubkey byteArrayRead byteArrayReadU32 byteArrayReadU64 byteArrayReadPubkey
  splTokenProgId splToken2022ProgId systemProgId incineratorId IsLiveSplAccount IsLiveSplMint MultisigShaped
  Authorizes TokenKept TokenAccountRule TokenProgramRule Chain)

namespace Bytes.Rule

set_option maxRecDepth 65536

def pk (b : ByteArray) (off : Nat) : Pubkey :=
  ⟨rd .b8 b off, rd .b8 b (off + 8), rd .b8 b (off + 16), rd .b8 b (off + 24)⟩

theorem pk_congr (x y : ByteArray) (j : Nat) (h : ∀ i, j ≤ i → i < j + 32 → x.get! i = y.get! i) :
    pk x j = pk y j := by
  unfold pk
  rw [r64_congr x y j (fun i a b => h i (by omega) (by omega)),
    r64_congr x y (j + 8) (fun i a b => h i (by omega) (by omega)),
    r64_congr x y (j + 16) (fun i a b => h i (by omega) (by omega)),
    r64_congr x y (j + 24) (fun i a b => h i (by omega) (by omega))]

theorem pk_of_key {x y : ByteArray} {i j : Nat} (h : key x i = key y j) : pk x i = pk y j := by
  unfold key at h
  simp only [Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  unfold pk
  rw [h1, h2, h3, h4]

theorem pk_token {x : ByteArray} {i : Nat} (h : key x i = TOKEN) : pk x i = splTokenProgId := by
  unfold key TOKEN at h
  simp only [Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  unfold pk
  rw [h1, h2, h3, h4] <;> rfl

theorem pk_token22 {x : ByteArray} {i : Nat} (h : key x i = TOKEN22) : pk x i = splToken2022ProgId := by
  unfold key TOKEN22 at h
  simp only [Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  unfold pk
  rw [h1, h2, h3, h4] <;> rfl

theorem his32 (x y : ByteArray) (o : Nat) (h : ∀ i, o ≤ i → i < o + 4 → byteArrayRead x i = byteArrayRead y i) :
    byteArrayReadU32 x o = byteArrayReadU32 y o := by
  unfold byteArrayReadU32
  rw [h o (by omega) (by omega), h (o + 1) (by omega) (by omega), h (o + 2) (by omega) (by omega),
    h (o + 3) (by omega) (by omega)]

theorem his64 (x y : ByteArray) (o : Nat) (h : ∀ i, o ≤ i → i < o + 8 → byteArrayRead x i = byteArrayRead y i) :
    byteArrayReadU64 x o = byteArrayReadU64 y o := by
  unfold byteArrayReadU64
  rw [his32 x y o (fun i a b => h i (by omega) (by omega)),
    his32 x y (o + 4) (fun i a b => h i (by omega) (by omega))]

theorem hisKey (x y : ByteArray) (o : Nat) (h : ∀ i, o ≤ i → i < o + 32 → byteArrayRead x i = byteArrayRead y i) :
    byteArrayReadPubkey x o = byteArrayReadPubkey y o := by
  unfold byteArrayReadPubkey
  rw [his64 x y o (fun i a b => h i (by omega) (by omega)),
    his64 x y (o + 8) (fun i a b => h i (by omega) (by omega)),
    his64 x y (o + 16) (fun i a b => h i (by omega) (by omega)),
    his64 x y (o + 24) (fun i a b => h i (by omega) (by omega))]

theorem u32_ne_zero (x : ByteArray) (o : Nat) (h : byteArrayRead x o ≠ 0) : byteArrayReadU32 x o ≠ 0 := by
  intro h0
  apply h
  have hn := congrArg UInt32.toNat h0
  unfold byteArrayReadU32 at hn
  rw [word4] at hn
  have hz : (0 : UInt32).toNat = 0 := rfl
  rw [hz] at hn
  have h8 : (byteArrayRead x o).toNat = 0 := by omega
  exact UInt8.toNat_inj.mp h8

theorem byte_ne_zero {b : ByteArray} {j : Nat} (h : rd .b1 b j = 1) : b.get! j ≠ 0 := by
  intro hz
  have h' : (b.get! j).toUInt64 = 1 := h
  rw [hz] at h'
  exact absurd h' (by decide)

theorem add_toNat (x y : UInt64) (h : x.toNat + y.toNat < 2 ^ 64) : (x + y).toNat = x.toNat + y.toNat := by
  rw [UInt64.toNat_add, Nat.mod_eq_of_lt h]

theorem add_le (x y : UInt64) (h : x.toNat + y.toNat < 2 ^ 64) : x.toNat ≤ (x + y).toNat := by
  rw [add_toNat x y h]; omega

theorem add_wraps (x y : UInt64) (h : 2 ^ 64 ≤ x.toNat + y.toNat) : (x + y).toNat < x.toNat := by
  have hx : x.toNat < 2 ^ 64 := UInt64.toNat_lt x
  have hy : y.toNat < 2 ^ 64 := UInt64.toNat_lt y
  rw [UInt64.toNat_add]
  first
    | omega
    | (rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]; omega)

structure At (b : ByteArray) (ownerOff lamOff dataOff : Nat) (a : ChainAcct) : Prop where
  owner : a.owner = pk b ownerOff
  lamports : a.lamports = rd .b8 b lamOff
  size : a.data.size = 165
  byte : ∀ i, i < 165 → byteArrayRead a.data i = b.get! (dataOff + i)

theorem At.r32 {b : ByteArray} {oo lo dO : Nat} {a : ChainAcct} (h : At b oo lo dO a) (i : Nat)
    (hi : i + 4 ≤ 165) : byteArrayReadU32 a.data i = readU32LE b (dO + i) := by
  unfold byteArrayReadU32 readU32LE
  rw [h.byte i (by omega), h.byte (i + 1) (by omega), h.byte (i + 2) (by omega), h.byte (i + 3) (by omega)] <;> rfl

theorem At.r64 {b : ByteArray} {oo lo dO : Nat} {a : ChainAcct} (h : At b oo lo dO a) (i : Nat)
    (hi : i + 8 ≤ 165) : byteArrayReadU64 a.data i = rd .b8 b (dO + i) := by
  unfold byteArrayReadU64
  rw [h.r32 i (by omega), h.r32 (i + 4) (by omega)] <;> rfl

theorem At.pubkey {b : ByteArray} {oo lo dO : Nat} {a : ChainAcct} (h : At b oo lo dO a) (i : Nat)
    (hi : i + 32 ≤ 165) : byteArrayReadPubkey a.data i = pk b (dO + i) := by
  unfold byteArrayReadPubkey pk
  rw [h.r64 i (by omega), h.r64 (i + 8) (by omega), h.r64 (i + 16) (by omega), h.r64 (i + 24) (by omega)] <;> rfl

theorem kept_dst {inp d : ByteArray} (F : Facts inp d) {aD bD : ChainAcct}
    (hA : At inp 20976 21008 21024 aD) (hB : At d 20976 21008 21024 bD)
    (look : Pubkey → ChainAcct) (rentMin : Nat) (signers : List Pubkey)
    (noWrap : (rd .b8 inp 21088).toNat + (amount inp).toNat < 2 ^ 64)
    (lamNoWrap : rd .b1 inp 205 = 1 → (rd .b8 inp 21008).toNat + (amount inp).toNat < 2 ^ 64)
    (nat : aD.splIsNative ≠ 0 → rd .b1 inp 205 ≠ 1 → amount inp = 0)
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
    · have hz : (amount inp).toNat = 0 := by rw [nat hn h3]; rfl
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

theorem authorizes {inp : ByteArray} (A : AuthFact inp) (look : Pubkey → ChainAcct) (signers : List Pubkey)
    (signed : rd .b1 inp 31441 ≠ 0 → pk inp 31448 ∈ signers)
    (authOwner : (look (pk inp 31448)).owner = pk inp 31480)
    (authSize : (look (pk inp 31448)).data.size = (rd .b8 inp 31520).toNat) :
    Authorizes look signers (pk inp 31448) := by
  rcases A.how with hm | hs
  · obtain ⟨hlen, hown⟩ := hm
    refine .inr ⟨?_, ?_⟩
    · rw [authOwner]
      rcases hown with h | h
      · exact .inr (pk_token22 h)
      · exact .inl (pk_token h)
    · rw [authSize, hlen] <;> rfl
  · exact .inl (signed hs)

theorem not_mint_165 {a : ChainAcct} (h : a.data.size = 165) : ¬ IsLiveSplMint a := by
  intro hm
  obtain ⟨_, h2, _⟩ := hm
  rw [h] at h2
  exact absurd h2 (by decide)

theorem rule_src {inp : ByteArray} (A : AuthFact inp) {aS bS : ChainAcct}
    (hA : At inp 48 80 96 aS) (hB : bS.data.size = 165)
    (look : Pubkey → ChainAcct) (rentMin : Nat) (signers : List Pubkey)
    (signed : rd .b1 inp 31441 ≠ 0 → pk inp 31448 ∈ signers)
    (authOwner : (look (pk inp 31448)).owner = pk inp 31480)
    (authSize : (look (pk inp 31448)).data.size = (rd .b8 inp 31520).toNat) :
    TokenProgramRule look rentMin signers aS (some bS) := by
  have hauth := authorizes A look signers signed authOwner authSize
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

theorem rule_dst {inp d : ByteArray} (F : Facts inp d) {aD bD : ChainAcct}
    (hA : At inp 20976 21008 21024 aD) (hB : At d 20976 21008 21024 bD)
    (look : Pubkey → ChainAcct) (rentMin : Nat) (signers : List Pubkey)
    (noWrap : (rd .b8 inp 21088).toNat + (amount inp).toNat < 2 ^ 64)
    (lamNoWrap : rd .b1 inp 205 = 1 → (rd .b8 inp 21008).toNat + (amount inp).toNat < 2 ^ 64)
    (nat : aD.splIsNative ≠ 0 → rd .b1 inp 205 ≠ 1 → amount inp = 0) :
    TokenProgramRule look rentMin signers aD (some bD) := by
  refine ⟨fun live => .inl ⟨bD, rfl, kept_dst F hA hB look rentMin signers noWrap lamNoWrap nat live⟩,
    fun hm => absurd hm (not_mint_165 hA.size), fun _ b hb hm => ?_⟩
  injection hb with hb
  subst hb
  exact absurd hm (not_mint_165 hB.size)

theorem token_rule_of_spec {inp d : ByteArray} {r : UInt64} (hs : 21096 ≤ inp.size)
    (ok : transferCheckedSpec inp = .ok r d)
    (look : Pubkey → ChainAcct) (rentMin : Nat) (signers : List Pubkey) (aS bS aD bD : ChainAcct)
    (hAS : At inp 48 80 96 aS) (hBS : At d 48 80 96 bS)
    (hAD : At inp 20976 21008 21024 aD) (hBD : At d 20976 21008 21024 bD)
    (signed : rd .b1 inp 31441 ≠ 0 → pk inp 31448 ∈ signers)
    (authOwner : (look (pk inp 31448)).owner = pk inp 31480)
    (authSize : (look (pk inp 31448)).data.size = (rd .b8 inp 31520).toNat)
    (noWrap : (rd .b8 inp 21088).toNat + (amount inp).toNat < 2 ^ 64)
    (lamNoWrap : rd .b1 inp 205 = 1 → (rd .b8 inp 21008).toNat + (amount inp).toNat < 2 ^ 64)
    (nat : aD.splIsNative ≠ 0 → rd .b1 inp 205 ≠ 1 → amount inp = 0) :
    r = 0 ∧ TokenProgramRule look rentMin signers aS (some bS) ∧
      TokenProgramRule look rentMin signers aD (some bD) :=
  ⟨(fin_of_ok ok).1,
    rule_src (auth_of_ok ok) hAS hBS.size look rentMin signers signed authOwner authSize,
    rule_dst (facts_of_fin hs (fin_of_ok ok).2) hAD hBD look rentMin signers noWrap lamNoWrap nat⟩

structure Un (look : Pubkey → ChainAcct) (signers : List Pubkey) (a : ChainAcct) : Prop where
  owner : ¬ Authorizes look signers a.splOwner
  delegate : a.splDelegateOpt = 0 ∨ ¬ Authorizes look signers a.splDelegate
  close : a.splCloseAuthOpt = 0 ∨ ¬ Authorizes look signers a.splCloseAuth
  notSystem : a.splOwner ≠ systemProgId
  notIncinerator : a.splOwner ≠ incineratorId

theorem kept_of_unsigned {look : Pubkey → ChainAcct} {rentMin : Nat} {signers : List Pubkey} {a b : ChainAcct}
    (live : IsLiveSplAccount a) (u : Un look signers a)
    (rule : TokenProgramRule look rentMin signers a (some b)) : TokenKept look rentMin signers a b := by
  have hr : TokenAccountRule look rentMin signers a (some b) := rule.account live
  unfold TokenAccountRule at hr
  rcases hr with ⟨b', hb, k⟩ | h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | h | h
  · injection hb with hb
    subst hb
    exact k
  · exact absurd h u.owner
  · rcases u.delegate with z | z
    · exact absurd z h1
    · exact absurd h2 z
  · rcases u.close with z | z
    · exact absurd z h1
    · exact absurd h2 z
  · exact absurd h u.notSystem
  · exact absurd h u.notIncinerator

inductive Bk (inp : ByteArray) (rentMin : Nat) (aD : ChainAcct) : Prop
  | w1 (notNative : aD.splIsNative = 0)
      (wrap : 2 ^ 64 ≤ (rd .b8 inp 21088).toNat + (amount inp).toNat)
  | w2 (srcNative : rd .b1 inp 205 = 1)
      (wrap : 2 ^ 64 ≤ (rd .b8 inp 21008).toNat + (amount inp).toNat)
  | w3 (native : aD.splIsNative ≠ 0) (srcNot : rd .b1 inp 205 ≠ 1)
      (backed : (rd .b8 inp 21088).toNat + rentMin ≤ (rd .b8 inp 21008).toNat)
      (noWrap : (rd .b8 inp 21088).toNat + (amount inp).toNat < 2 ^ 64)
      (over : (rd .b8 inp 21008).toNat < (rd .b8 inp 21088).toNat + (amount inp).toNat + rentMin)

theorem r_f {inp d : ByteArray} (F : Facts inp d) {aD bD : ChainAcct}
    (hA : At inp 20976 21008 21024 aD) (hB : At d 20976 21008 21024 bD)
    (look : Pubkey → ChainAcct) (rentMin : Nat) (signers : List Pubkey)
    (live : IsLiveSplAccount aD) (u : Un look signers aD) (br : Bk inp rentMin aD) :
    ¬ TokenProgramRule look rentMin signers aD (some bD) := by
  intro rule
  have k := kept_of_unsigned live u rule
  have eA : aD.splAmount = rd .b8 inp 21088 := hA.r64 64 (by omega)
  have eB : bD.splAmount = rd .b8 d 21088 := hB.r64 64 (by omega)
  have lA : aD.lamports = rd .b8 inp 21008 := hA.lamports
  have lB : bD.lamports = rd .b8 d 21008 := hB.lamports
  have hx : (rd .b8 inp 21088).toNat < 2 ^ 64 := UInt64.toNat_lt _
  have hy : (rd .b8 inp 21008).toNat < 2 ^ 64 := UInt64.toNat_lt _
  cases br with
  | w1 notNative wrap =>
    have hlt : (rd .b8 d 21088).toNat < (rd .b8 inp 21088).toNat := by
      rcases F.shape with ⟨hz, _, _⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩
      · have h0 : (amount inp).toNat = 0 := by rw [hz]; rfl
        omega
      · rw [h1]; exact add_wraps _ _ wrap
      · rw [h1]; exact add_wraps _ _ wrap
    rcases k.amount with h | ⟨h, _⟩
    · rw [eA, eB] at h
      omega
    · exact h notNative
  | w2 srcNative wrap =>
    have hl := k.lamports
    rw [lA, lB] at hl
    rcases F.shape with ⟨hz, _, _⟩ | ⟨_, _, h3⟩ | ⟨_, h2, _⟩
    · have h0 : (amount inp).toNat = 0 := by rw [hz]; rfl
      omega
    · exact h3 srcNative
    · rw [h2] at hl
      have hw := add_wraps _ _ wrap
      omega
  | w3 native srcNot backed noWrap over =>
    have hb := k.backed native (by rw [eA, lA]; exact backed)
    rw [eB, lB] at hb
    rcases F.shape with ⟨hz, h1, h2⟩ | ⟨h1, h2, _⟩ | ⟨_, _, h3⟩
    · have h0 : (amount inp).toNat = 0 := by rw [hz]; rfl
      rw [h1, h2] at hb
      omega
    · rw [h1, h2, add_toNat _ _ noWrap] at hb
      omega
    · exact srcNot h3

theorem t_f_s {inp d : ByteArray} {r : UInt64} (hs : 21096 ≤ inp.size)
    (ok : transferCheckedSpec inp = .ok r d)
    (look : Pubkey → ChainAcct) (rentMin : Nat) (signers : List Pubkey) (aD bD : ChainAcct)
    (hAD : At inp 20976 21008 21024 aD) (hBD : At d 20976 21008 21024 bD)
    (live : IsLiveSplAccount aD) (u : Un look signers aD) (br : Bk inp rentMin aD) :
    ¬ TokenProgramRule look rentMin signers aD (some bD) :=
  r_f (facts_of_fin hs (fin_of_ok ok).2) hAD hBD look rentMin signers live u br

theorem token_rule_on_mainnet (sys : SyscallHandler) (m : GuestMem) (inp : ByteArray) (c : Int64)
    (stk : ByteArray) (fp : Nat) (x0 x2 x3 x4 x5 x6 x7 x8 x9 x10 : UInt64)
    (L : Layout m inp) (F : Frame m stk x10 fp) (hc : (153 : Int) ≤ c.toInt) (G : Guard inp)
    (look : Pubkey → ChainAcct) (rentMin : Nat) (signers : List Pubkey) (aS aD : ChainAcct)
    (hAS : At inp 48 80 96 aS) (hAD : At inp 20976 21008 21024 aD)
    (signed : rd .b1 inp 31441 ≠ 0 → pk inp 31448 ∈ signers)
    (authOwner : (look (pk inp 31448)).owner = pk inp 31480)
    (authSize : (look (pk inp 31448)).data.size = (rd .b8 inp 31520).toNat)
    (noWrap : (rd .b8 inp 21088).toNat + (amount inp).toNat < 2 ^ 64)
    (lamNoWrap : rd .b1 inp 205 = 1 → (rd .b8 inp 21008).toNat + (amount inp).toNat < 2 ^ 64)
    (nat : aD.splIsNative ≠ 0 → rd .b1 inp 205 ≠ 1 → amount inp = 0) :
    ∃ prog o, load elf = .ok prog ∧ prog.entryPc = 225 ∧
      Reaches prog sys (mkSt x0 0x400000000 x2 x3 x4 x5 x6 x7 x8 x9 x10 225 c #[] m) o ∧
      view o = transferCheckedSpec inp ∧
      ((∃ code custom, view o = .err code custom) ∨
        (∃ d, view o = .ok 0 d ∧ ∀ bS bD, At d 48 80 96 bS → At d 20976 21008 21024 bD →
          TokenProgramRule look rentMin signers aS (some bS) ∧
          TokenProgramRule look rentMin signers aD (some bD))) := by
  obtain ⟨p, o, hp, he, hr, hv⟩ := transfer_checked_on_mainnet sys m inp c stk fp x0 x2 x3 x4 x5 x6 x7 x8 x9 x10 L F hc G
  have hs : 21096 ≤ inp.size := by have := G.hsz; omega
  refine ⟨p, o, hp, he, hr, hv, ?_⟩
  have hE := spec_ends inp
  rw [hv]
  cases h : transferCheckedSpec inp with
  | ok r d =>
    have hr0 : r = 0 := (fin_of_ok h).1
    subst hr0
    exact .inr ⟨d, rfl, fun bS bD hBS hBD =>
      (token_rule_of_spec hs h look rentMin signers aS bS aD bD hAS hBS hAD hBD signed authOwner authSize noWrap
        lamNoWrap nat).2⟩
  | err code custom => exact .inl ⟨code, custom, rfl⟩
  | other pc =>
    rw [h] at hE
    cases hE

structure Invariant (inp : ByteArray) (aD : ChainAcct) : Prop where
  amounts : (rd .b8 inp 160).toNat + (rd .b8 inp 21088).toNat < 2 ^ 64
  lamports : (rd .b8 inp 80).toNat + (rd .b8 inp 21008).toNat < 2 ^ 64
  covered : rd .b1 inp 205 = 1 → (rd .b8 inp 160).toNat ≤ (rd .b8 inp 80).toNat
  tags : aD.splIsNative ≠ 0 → rd .b1 inp 205 = 1

theorem hyps_of_invariant {inp d : ByteArray} {r : UInt64} (ok : transferCheckedSpec inp = .ok r d)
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

theorem token_rule_on_mainnet_of_invariant (sys : SyscallHandler) (m : GuestMem) (inp : ByteArray) (c : Int64)
    (stk : ByteArray) (fp : Nat) (x0 x2 x3 x4 x5 x6 x7 x8 x9 x10 : UInt64)
    (L : Layout m inp) (F : Frame m stk x10 fp) (hc : (153 : Int) ≤ c.toInt) (G : Guard inp)
    (look : Pubkey → ChainAcct) (rentMin : Nat) (signers : List Pubkey) (aS aD : ChainAcct)
    (hAS : At inp 48 80 96 aS) (hAD : At inp 20976 21008 21024 aD)
    (signed : rd .b1 inp 31441 ≠ 0 → pk inp 31448 ∈ signers)
    (authOwner : (look (pk inp 31448)).owner = pk inp 31480)
    (authSize : (look (pk inp 31448)).data.size = (rd .b8 inp 31520).toNat)
    (I : Invariant inp aD) :
    ∃ prog o, load elf = .ok prog ∧ prog.entryPc = 225 ∧
      Reaches prog sys (mkSt x0 0x400000000 x2 x3 x4 x5 x6 x7 x8 x9 x10 225 c #[] m) o ∧
      view o = transferCheckedSpec inp ∧
      ((∃ code custom, view o = .err code custom) ∨
        (∃ d, view o = .ok 0 d ∧ ∀ bS bD, At d 48 80 96 bS → At d 20976 21008 21024 bD →
          TokenProgramRule look rentMin signers aS (some bS) ∧
          TokenProgramRule look rentMin signers aD (some bD))) := by
  obtain ⟨p, o, hp, he, hr, hv⟩ := transfer_checked_on_mainnet sys m inp c stk fp x0 x2 x3 x4 x5 x6 x7 x8 x9 x10 L F hc G
  have hs : 21096 ≤ inp.size := by have := G.hsz; omega
  refine ⟨p, o, hp, he, hr, hv, ?_⟩
  have hE := spec_ends inp
  rw [hv]
  cases h : transferCheckedSpec inp with
  | ok r d =>
    obtain ⟨noWrap, lamNoWrap, nat⟩ := hyps_of_invariant h I
    have hr0 : r = 0 := (fin_of_ok h).1
    subst hr0
    exact .inr ⟨d, rfl, fun bS bD hBS hBD =>
      (token_rule_of_spec hs h look rentMin signers aS bS aD bD hAS hBS hAD hBD signed authOwner authSize noWrap
        lamNoWrap nat).2⟩
  | err code custom => exact .inl ⟨code, custom, rfl⟩
  | other pc =>
    rw [h] at hE
    cases hE

theorem acctOrEmpty_some {ch : Chain} {k : Pubkey} {a : ChainAcct} (h : ch.accts k = some a) :
    ch.acctOrEmpty k = a := by
  first
    | (unfold LeanSVM.Verify.Chain.acctOrEmpty; rw [h])
    | simp [LeanSVM.Verify.Chain.acctOrEmpty, h]

theorem acctOrEmpty_none_data {ch : Chain} {k : Pubkey} (h : ch.accts k = none) :
    (ch.acctOrEmpty k).data = ByteArray.empty := by
  first
    | (unfold LeanSVM.Verify.Chain.acctOrEmpty; rw [h])
    | simp [LeanSVM.Verify.Chain.acctOrEmpty, h]

theorem rule_absent (look : Pubkey → ChainAcct) (rentMin : Nat) (signers : List Pubkey) (a : ChainAcct)
    (h : a.data = ByteArray.empty) : TokenProgramRule look rentMin signers a none := by
  refine ⟨fun live => ?_, fun mint => ?_, fun _ b hb _ => by cases hb⟩
  · obtain ⟨_, hsz, _⟩ := live
    rw [h] at hsz
    first
      | exact absurd hsz (by decide)
      | exact absurd hsz (by simp)
  · obtain ⟨_, hsz, _⟩ := mint
    rw [h] at hsz
    first
      | exact absurd hsz (by decide)
      | exact absurd hsz (by simp)

theorem token_rule_all_accounts (sys : SyscallHandler) (m : GuestMem) (inp : ByteArray) (c : Int64)
    (stk : ByteArray) (fp : Nat) (x0 x2 x3 x4 x5 x6 x7 x8 x9 x10 : UInt64)
    (L : Layout m inp) (F : Frame m stk x10 fp) (hc : (153 : Int) ≤ c.toInt) (G : Guard inp)
    (ch ch' : Chain) (rentMin : Nat) (signers : List Pubkey) (kS kD : Pubkey) (aS aD : ChainAcct)
    (hcS : ch.accts kS = some aS) (hcD : ch.accts kD = some aD)
    (hAS : At inp 48 80 96 aS) (hAD : At inp 20976 21008 21024 aD)
    (signed : rd .b1 inp 31441 ≠ 0 → pk inp 31448 ∈ signers)
    (authOwner : (ch.acctOrEmpty (pk inp 31448)).owner = pk inp 31480)
    (authSize : (ch.acctOrEmpty (pk inp 31448)).data.size = (rd .b8 inp 31520).toNat)
    (I : Invariant inp aD) :
    ∃ prog o, load elf = .ok prog ∧ prog.entryPc = 225 ∧
      Reaches prog sys (mkSt x0 0x400000000 x2 x3 x4 x5 x6 x7 x8 x9 x10 225 c #[] m) o ∧
      view o = transferCheckedSpec inp ∧
      ((∃ code custom, view o = .err code custom) ∨
        (∃ d, view o = .ok 0 d ∧ ∀ bS bD, At d 48 80 96 bS → At d 20976 21008 21024 bD →
          ch'.accts kS = some bS → ch'.accts kD = some bD →
          (∀ k, k ≠ kS → k ≠ kD → ch'.accts k = ch.accts k) →
          ∀ k, TokenProgramRule ch.acctOrEmpty rentMin signers (ch.acctOrEmpty k) (ch'.accts k))) := by
  obtain ⟨p, o, hp, he, hr, hv, h⟩ :=
    token_rule_on_mainnet_of_invariant sys m inp c stk fp x0 x2 x3 x4 x5 x6 x7 x8 x9 x10 L F hc G
      ch.acctOrEmpty rentMin signers aS aD hAS hAD signed authOwner authSize I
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

theorem t_f_m (sys : SyscallHandler) (m : GuestMem) (inp : ByteArray) (c : Int64)
    (stk : ByteArray) (fp : Nat) (x0 x2 x3 x4 x5 x6 x7 x8 x9 x10 : UInt64)
    (L : Layout m inp) (F : Frame m stk x10 fp) (hc : (153 : Int) ≤ c.toInt) (G : Guard inp)
    (look : Pubkey → ChainAcct) (rentMin : Nat) (signers : List Pubkey) (aD : ChainAcct)
    (hAD : At inp 20976 21008 21024 aD)
    (live : IsLiveSplAccount aD) (u : Un look signers aD) (br : Bk inp rentMin aD) :
    ∃ prog o, load elf = .ok prog ∧ prog.entryPc = 225 ∧
      Reaches prog sys (mkSt x0 0x400000000 x2 x3 x4 x5 x6 x7 x8 x9 x10 225 c #[] m) o ∧
      view o = transferCheckedSpec inp ∧
      ∀ r d, view o = .ok r d → ∀ bD, At d 20976 21008 21024 bD →
        ¬ TokenProgramRule look rentMin signers aD (some bD) := by
  obtain ⟨p, o, hp, he, hr, hv⟩ := transfer_checked_on_mainnet sys m inp c stk fp x0 x2 x3 x4 x5 x6 x7 x8 x9 x10 L F hc G
  have hs : 21096 ≤ inp.size := by have := G.hsz; omega
  refine ⟨p, o, hp, he, hr, hv, fun r d h bD hBD => ?_⟩
  rw [hv] at h
  exact t_f_s hs h look rentMin signers aD bD hAD hBD live u br

end Bytes.Rule
