import Bytes.TransferCheckedSpec

open LeanSvmJit.Sbpf Bytes Bytes.Token

namespace Bytes.TransferChecked

set_option maxRecDepth 65536

theorem b8n : (MemWidth.bytes .b8).toNat = 8 := by decide
theorem b1n : (MemWidth.bytes .b1).toNat = 1 := by decide

theorem g_w8 (b : ByteArray) (o : Nat) (v : UInt64) (j : Nat) (h : j < o ∨ o + 8 ≤ j) :
    (writeBytesLE b o .b8 v).get! j = b.get! j :=
  get!_writeBytesLE_out b o .b8 v j (by rw [b8n]; exact h)

theorem g_w1 (b : ByteArray) (o : Nat) (v : UInt64) (j : Nat) (h : j < o ∨ o + 1 ≤ j) :
    (writeBytesLE b o .b1 v).get! j = b.get! j :=
  get!_writeBytesLE_out b o .b1 v j (by rw [b1n]; exact h)

theorem r64_congr (x y : ByteArray) (j : Nat) (h : ∀ i, j ≤ i → i < j + 8 → x.get! i = y.get! i) :
    rd .b8 x j = rd .b8 y j := by
  show readU64LE x j = readU64LE y j
  unfold readU64LE readU32LE
  rw [h j (by omega) (by omega), h (j + 1) (by omega) (by omega), h (j + 2) (by omega) (by omega),
    h (j + 3) (by omega) (by omega), h (j + 4) (by omega) (by omega), h (j + 4 + 1) (by omega) (by omega),
    h (j + 4 + 2) (by omega) (by omega), h (j + 4 + 3) (by omega) (by omega)]

theorem r64_w8 (b : ByteArray) (o : Nat) (v : UInt64) (j : Nat) (h : j + 8 ≤ o ∨ o + 8 ≤ j) :
    rd .b8 (writeBytesLE b o .b8 v) j = rd .b8 b j :=
  r64_congr _ _ j (fun i h1 h2 => g_w8 b o v i (by omega))

theorem used_eq (inp : ByteArray) : delegateUsed inp =
    if rd .b8 inp 217 ≠ amount inp then writeBytesLE inp 217 .b8 (rd .b8 inp 217 - amount inp)
    else writeBytesLE (writeBytesLE inp 217 .b8 (rd .b8 inp 217 - amount inp)) 168 .b1 0 := rfl

theorem used_get (inp : ByteArray) (j : Nat) (a : j < 168 ∨ 169 ≤ j) (b : j < 217 ∨ 225 ≤ j) :
    (delegateUsed inp).get! j = inp.get! j := by
  rw [used_eq]
  split
  · exact g_w8 inp 217 _ j (by omega)
  · rw [g_w1 _ 168 _ j (by omega)]
    exact g_w8 inp 217 _ j (by omega)

theorem used_size (inp : ByteArray) : (delegateUsed inp).size = inp.size := by
  rw [used_eq]
  split <;> simp only [size_writeBytesLE]

theorem moved_eq (inp d : ByteArray) : ∃ d1 d2 : ByteArray,
    d1 = writeBytesLE d 160 .b8 (rd .b8 inp 160 - amount inp) ∧
    d2 = writeBytesLE d1 21088 .b8 (rd .b8 d1 21088 + amount inp) ∧
    moved inp d = if rd .b1 d2 205 ≠ 1 then d2 else
      writeBytesLE (writeBytesLE d2 80 .b8 (rd .b8 d2 80 - amount inp)) 21008 .b8
        (rd .b8 (writeBytesLE d2 80 .b8 (rd .b8 d2 80 - amount inp)) 21008 + amount inp) :=
  ⟨_, _, rfl, rfl, rfl⟩

theorem moved_get (inp d0 : ByteArray) (j : Nat) (a : j < 80 ∨ 88 ≤ j) (b : j < 160 ∨ 168 ≤ j)
    (c : j < 21008 ∨ 21016 ≤ j) (e : j < 21088 ∨ 21096 ≤ j) : (moved inp d0).get! j = d0.get! j := by
  obtain ⟨d1, d2, h1, h2, hm⟩ := moved_eq inp d0
  have e2 : d2.get! j = d0.get! j := by
    rw [h2, g_w8 d1 21088 _ j (by omega), h1, g_w8 d0 160 _ j (by omega)]
  rw [hm]
  split
  · exact e2
  · rw [g_w8 _ 21008 _ j (by omega), g_w8 _ 80 _ j (by omega)]
    exact e2

theorem moved_amount (inp d0 : ByteArray) (hs : 21096 ≤ d0.size) :
    rd .b8 (moved inp d0) 21088 = rd .b8 d0 21088 + amount inp := by
  obtain ⟨d1, d2, h1, h2, hm⟩ := moved_eq inp d0
  have s1 : d1.size = d0.size := by rw [h1, size_writeBytesLE]
  have e2 : rd .b8 d2 21088 = rd .b8 d0 21088 + amount inp := by
    rw [h2, rd8_write8 d1 21088 _ (by omega), h1, r64_w8 d0 160 _ 21088 (by omega)]
  rw [hm]
  split
  · exact e2
  · rw [r64_w8 _ 21008 _ 21088 (by omega), r64_w8 _ 80 _ 21088 (by omega)]
    exact e2

theorem moved_lam (inp d0 : ByteArray) (hs : 21096 ≤ d0.size) :
    (rd .b1 d0 205 ≠ 1 → rd .b8 (moved inp d0) 21008 = rd .b8 d0 21008) ∧
    (rd .b1 d0 205 = 1 → rd .b8 (moved inp d0) 21008 = rd .b8 d0 21008 + amount inp) := by
  obtain ⟨d1, d2, h1, h2, hm⟩ := moved_eq inp d0
  have s1 : d1.size = d0.size := by rw [h1, size_writeBytesLE]
  have s2 : d2.size = d0.size := by rw [h2, size_writeBytesLE, s1]
  have h205 : rd .b1 d2 205 = rd .b1 d0 205 := by
    show (d2.get! 205).toUInt64 = (d0.get! 205).toUInt64
    rw [h2, g_w8 d1 21088 _ 205 (by omega), h1, g_w8 d0 160 _ 205 (by omega)]
  have e2 : rd .b8 d2 21008 = rd .b8 d0 21008 := by
    rw [h2, r64_w8 d1 21088 _ 21008 (by omega), h1, r64_w8 d0 160 _ 21008 (by omega)]
  have s3 : 21008 + 8 ≤ (writeBytesLE d2 80 .b8 (rd .b8 d2 80 - amount inp)).size := by
    rw [size_writeBytesLE, s2]; omega
  constructor
  · intro hne
    have hne2 : rd .b1 d2 205 ≠ 1 := by rw [h205]; exact hne
    rw [hm, if_pos hne2]
    exact e2
  · intro he
    have he2 : ¬ rd .b1 d2 205 ≠ 1 := by rw [h205]; exact fun h => h he
    rw [hm, if_neg he2, rd8_write8 (writeBytesLE d2 80 .b8 (rd .b8 d2 80 - amount inp)) 21008 _ s3,
      r64_w8 d2 80 _ 21008 (by omega), e2]

structure OkImp (Q : UInt64 → ByteArray → Prop) (res : Res) : Prop where
  imp : ∀ r d, res = .ok r d → Q r d

theorem OkImp.err {Q : UInt64 → ByteArray → Prop} {c k : UInt64} : OkImp Q (.err c k) :=
  ⟨fun _ _ h => by cases h⟩

theorem OkImp.ok {Q : UInt64 → ByteArray → Prop} {r : UInt64} {d : ByteArray} (h : Q r d) : OkImp Q (.ok r d) :=
  ⟨fun r' d' e => by
    injection e with e1 e2
    subst e1; subst e2
    exact h⟩

theorem OkImp.ite {Q : UInt64 → ByteArray → Prop} {p : Prop} {_ : Decidable p} {x y : Res}
    (hx : OkImp Q x) (hy : OkImp Q y) : OkImp Q (if p then x else y) := by
  split
  · exact hx
  · exact hy

theorem OkImp.ite' {Q : UInt64 → ByteArray → Prop} {p : Prop} {_ : Decidable p} {x y : Res}
    (hx : p → OkImp Q x) (hy : ¬ p → OkImp Q y) : OkImp Q (if p then x else y) := by
  split
  · exact hx ‹_›
  · exact hy ‹_›

theorem spec_tail {Q : UInt64 → ByteArray → Prop} (inp : ByteArray)
    (h : OkImp Q (if rd .b1 inp 168 = 1 ∧ key inp 172 = key inp 31448 then delegatePath inp else ownerPath inp)) :
    OkImp Q (transferCheckedSpec inp) := by
  unfold transferCheckedSpec
  iterate 9 (apply OkImp.ite OkImp.err)
  apply OkImp.ite (OkImp.ite OkImp.err OkImp.err)
  apply OkImp.ite OkImp.err
  exact h

theorem withAuth_pass {Q : UInt64 → ByteArray → Prop} (inp : ByteArray) (k : Res) (hk : OkImp Q k) :
    OkImp Q (withAuthority inp k) := by
  unfold withAuthority
  exact OkImp.ite (OkImp.ite (OkImp.ite OkImp.err OkImp.err) (OkImp.ite hk OkImp.err)) (OkImp.ite OkImp.err hk)

def Fin (inp d : ByteArray) : Prop :=
  ∃ d0, (d0 = inp ∨ d0 = delegateUsed inp) ∧ ((amount inp = 0 ∧ d = d0) ∨ (amount inp ≠ 0 ∧ d = moved inp d0))

abbrev QF (inp : ByteArray) : UInt64 → ByteArray → Prop := fun r d => r = 0 ∧ Fin inp d

theorem finish_fin (inp d0 : ByteArray) (h0 : d0 = inp ∨ d0 = delegateUsed inp) :
    OkImp (QF inp) (finish inp d0) := by
  unfold finish
  exact OkImp.ite' (fun hz => OkImp.ite (OkImp.ok (Q := QF inp) ⟨rfl, d0, h0, .inl ⟨hz, rfl⟩⟩) OkImp.err)
    (fun hnz => OkImp.ok (Q := QF inp) ⟨rfl, d0, h0, .inr ⟨hnz, rfl⟩⟩)

theorem fin_of_ok {inp : ByteArray} {r : UInt64} {d : ByteArray} (h : transferCheckedSpec inp = .ok r d) :
    r = 0 ∧ Fin inp d := by
  have hd : OkImp (QF inp) (delegatePath inp) := by
    unfold delegatePath delegateSpend
    exact withAuth_pass inp _ (OkImp.ite OkImp.err (finish_fin inp (delegateUsed inp) (.inr rfl)))
  have ho : OkImp (QF inp) (ownerPath inp) := by
    unfold ownerPath
    exact OkImp.ite OkImp.err (withAuth_pass inp _ (finish_fin inp inp (.inl rfl)))
  exact (spec_tail inp (OkImp.ite hd ho)).imp r d h

structure Facts (inp d : ByteArray) : Prop where

  get : ∀ j, (j < 80 ∨ 88 ≤ j) → (j < 160 ∨ 169 ≤ j) → (j < 217 ∨ 225 ≤ j) → (j < 21008 ∨ 21016 ≤ j) →
    (j < 21088 ∨ 21096 ≤ j) → d.get! j = inp.get! j
  shape :
    (amount inp = 0 ∧ rd .b8 d 21088 = rd .b8 inp 21088 ∧ rd .b8 d 21008 = rd .b8 inp 21008) ∨
    (rd .b8 d 21088 = rd .b8 inp 21088 + amount inp ∧ rd .b8 d 21008 = rd .b8 inp 21008 ∧ rd .b1 inp 205 ≠ 1) ∨
    (rd .b8 d 21088 = rd .b8 inp 21088 + amount inp ∧ rd .b8 d 21008 = rd .b8 inp 21008 + amount inp ∧
      rd .b1 inp 205 = 1)

theorem facts_of_fin {inp d : ByteArray} (hs : 21096 ≤ inp.size) (h : Fin inp d) : Facts inp d := by
  obtain ⟨d0, h0, hd⟩ := h
  have g0 : ∀ j, (j < 168 ∨ 169 ≤ j) → (j < 217 ∨ 225 ≤ j) → d0.get! j = inp.get! j := by
    intro j a b
    rcases h0 with h0 | h0
    · rw [h0]
    · rw [h0]; exact used_get inp j a b
  have s0 : d0.size = inp.size := by
    rcases h0 with h0 | h0
    · rw [h0]
    · rw [h0]; exact used_size inp
  have w0 : ∀ j, (j + 8 ≤ 168 ∨ 169 ≤ j) → (j + 8 ≤ 217 ∨ 225 ≤ j) → rd .b8 d0 j = rd .b8 inp j :=
    fun j a b => r64_congr d0 inp j (fun i h1 h2 => g0 i (by omega) (by omega))
  have b205 : rd .b1 d0 205 = rd .b1 inp 205 := by
    show (d0.get! 205).toUInt64 = (inp.get! 205).toUInt64
    rw [g0 205 (by omega) (by omega)]
  rcases hd with ⟨hz, hd⟩ | ⟨_, hd⟩
  · rw [hd]
    exact ⟨fun j _ b c _ _ => g0 j (by omega) (by omega),
      .inl ⟨hz, w0 21088 (by omega) (by omega), w0 21008 (by omega) (by omega)⟩⟩
  · rw [hd]
    have hm := moved_amount inp d0 (by rw [s0]; exact hs)
    have hl := moved_lam inp d0 (by rw [s0]; exact hs)
    refine ⟨fun j a b c e f => ?_, ?_⟩
    · rw [moved_get inp d0 j a (by omega) e f]
      exact g0 j (by omega) (by omega)
    · by_cases hc : rd .b1 inp 205 = 1
      · exact .inr (.inr ⟨by rw [hm, w0 21088 (by omega) (by omega)],
          by rw [hl.2 (by rw [b205]; exact hc), w0 21008 (by omega) (by omega)], hc⟩)
      · exact .inr (.inl ⟨by rw [hm, w0 21088 (by omega) (by omega)],
          by rw [hl.1 (by rw [b205]; exact hc), w0 21008 (by omega) (by omega)], hc⟩)

structure AuthFact (inp : ByteArray) : Prop where
  who : key inp 128 = key inp 31448 ∨ (rd .b1 inp 168 = 1 ∧ key inp 172 = key inp 31448)
  how : isMultisig inp ∨ rd .b1 inp 31441 ≠ 0

theorem withAuth_fact (inp : ByteArray) (k : Res) {r : UInt64} {d : ByteArray}
    (h : withAuthority inp k = .ok r d) : isMultisig inp ∨ rd .b1 inp 31441 ≠ 0 := by
  unfold withAuthority at h
  by_cases hm : isMultisig inp
  · exact .inl hm
  · rw [if_neg hm] at h
    by_cases hs : rd .b1 inp 31441 = 0
    · rw [if_pos hs] at h
      cases h
    · exact .inr hs

theorem auth_of_ok {inp : ByteArray} {r : UInt64} {d : ByteArray} (h : transferCheckedSpec inp = .ok r d) :
    AuthFact inp := by
  have hd : (rd .b1 inp 168 = 1 ∧ key inp 172 = key inp 31448) →
      OkImp (fun _ _ => AuthFact inp) (delegatePath inp) := by
    intro hc
    refine ⟨fun r d h => ?_⟩
    unfold delegatePath at h
    exact ⟨.inr hc, withAuth_fact inp _ h⟩
  have ho : OkImp (fun _ _ => AuthFact inp) (ownerPath inp) := by
    refine ⟨fun r d h => ?_⟩
    unfold ownerPath at h
    by_cases hk : key inp 128 ≠ key inp 31448
    · rw [if_pos hk] at h
      cases h
    · rw [if_neg hk] at h
      exact ⟨.inl (Classical.byContradiction hk), withAuth_fact inp _ h⟩
  exact (spec_tail inp (OkImp.ite' hd (fun _ => ho))).imp r d h

theorem funds_of_ok {inp : ByteArray} {r : UInt64} {d : ByteArray} (h : transferCheckedSpec inp = .ok r d) :
    ¬ rd .b8 inp 160 < amount inp := by
  have H : OkImp (fun _ _ => ¬ rd .b8 inp 160 < amount inp) (transferCheckedSpec inp) := by
    unfold transferCheckedSpec
    iterate 6 (apply OkImp.ite OkImp.err)
    apply OkImp.ite' (fun _ => OkImp.err)
    intro hn
    exact ⟨fun _ _ _ => hn⟩
  exact H.imp r d h

inductive Ends : Res → Prop
  | ok (r : UInt64) (d : ByteArray) : Ends (.ok r d)
  | err (c k : UInt64) : Ends (.err c k)

theorem Ends.ite {p : Prop} {_ : Decidable p} {x y : Res} (hx : Ends x) (hy : Ends y) :
    Ends (if p then x else y) := by
  split
  · exact hx
  · exact hy

theorem spec_ends (inp : ByteArray) : Ends (transferCheckedSpec inp) := by
  have hf : ∀ d0, Ends (finish inp d0) := by
    intro d0
    unfold finish
    exact Ends.ite (Ends.ite (Ends.ok _ _) (Ends.err _ _)) (Ends.ok _ _)
  have hw : ∀ k, Ends k → Ends (withAuthority inp k) := by
    intro k hk
    unfold withAuthority
    exact Ends.ite (Ends.ite (Ends.ite (Ends.err _ _) (Ends.err _ _)) (Ends.ite hk (Ends.err _ _)))
      (Ends.ite (Ends.err _ _) hk)
  have hd : Ends (delegatePath inp) := by
    unfold delegatePath delegateSpend
    exact hw _ (Ends.ite (Ends.err _ _) (hf _))
  have ho : Ends (ownerPath inp) := by
    unfold ownerPath
    exact Ends.ite (Ends.err _ _) (hw _ (hf _))
  unfold transferCheckedSpec
  iterate 9 (apply Ends.ite (Ends.err _ _))
  apply Ends.ite (Ends.ite (Ends.err _ _) (Ends.err _ _))
  apply Ends.ite (Ends.err _ _)
  exact Ends.ite hd ho

end Bytes.TransferChecked
