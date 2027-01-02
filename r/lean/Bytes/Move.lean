import Bytes.TransferCheckedFacts

open LeanSvmJit.Sbpf Bytes Bytes.Token Bytes.TransferChecked

namespace Bytes.Move

set_option maxRecDepth 65536

def moved (a : UInt64) (inp d : ByteArray) : ByteArray :=
  let d1 := writeBytesLE d 160 .b8 (rd .b8 inp 160 - a)
  let d2 := writeBytesLE d1 21088 .b8 (rd .b8 d1 21088 + a)
  if rd .b1 d2 205 ≠ 1 then d2
  else
    let d3 := writeBytesLE d2 80 .b8 (rd .b8 d2 80 - a)
    writeBytesLE d3 21008 .b8 (rd .b8 d3 21008 + a)

def finish (a : UInt64) (inp d : ByteArray) : Res :=
  if a = 0 then
    if key d 48 = TOKEN ∧ key d 20976 = TOKEN then .ok 0 d else .err 6 0
  else .ok 0 (moved a inp d)

def delegateUsed (a : UInt64) (inp : ByteArray) : ByteArray :=
  let d1 := writeBytesLE inp 217 .b8 (rd .b8 inp 217 - a)
  if rd .b8 inp 217 ≠ a then d1 else writeBytesLE d1 168 .b1 0

def delegateSpend (a : UInt64) (inp : ByteArray) : Res :=
  if rd .b8 inp 217 < a then .err 0 1 else finish a inp (delegateUsed a inp)

theorem used_eq (a : UInt64) (inp : ByteArray) : delegateUsed a inp =
    if rd .b8 inp 217 ≠ a then writeBytesLE inp 217 .b8 (rd .b8 inp 217 - a)
    else writeBytesLE (writeBytesLE inp 217 .b8 (rd .b8 inp 217 - a)) 168 .b1 0 := rfl

theorem used_get (a : UInt64) (inp : ByteArray) (j : Nat) (h1 : j < 168 ∨ 169 ≤ j) (h2 : j < 217 ∨ 225 ≤ j) :
    (delegateUsed a inp).get! j = inp.get! j := by
  rw [used_eq]
  split
  · exact g_w8 inp 217 _ j (by omega)
  · rw [g_w1 _ 168 _ j (by omega)]
    exact g_w8 inp 217 _ j (by omega)

theorem used_size (a : UInt64) (inp : ByteArray) : (delegateUsed a inp).size = inp.size := by
  rw [used_eq]
  split <;> simp only [size_writeBytesLE]

theorem moved_eq (a : UInt64) (inp d : ByteArray) : ∃ d1 d2 : ByteArray,
    d1 = writeBytesLE d 160 .b8 (rd .b8 inp 160 - a) ∧
    d2 = writeBytesLE d1 21088 .b8 (rd .b8 d1 21088 + a) ∧
    moved a inp d = if rd .b1 d2 205 ≠ 1 then d2 else
      writeBytesLE (writeBytesLE d2 80 .b8 (rd .b8 d2 80 - a)) 21008 .b8
        (rd .b8 (writeBytesLE d2 80 .b8 (rd .b8 d2 80 - a)) 21008 + a) :=
  ⟨_, _, rfl, rfl, rfl⟩

theorem moved_get (a : UInt64) (inp d0 : ByteArray) (j : Nat) (h1 : j < 80 ∨ 88 ≤ j) (h2 : j < 160 ∨ 168 ≤ j)
    (h3 : j < 21008 ∨ 21016 ≤ j) (h4 : j < 21088 ∨ 21096 ≤ j) : (moved a inp d0).get! j = d0.get! j := by
  obtain ⟨d1, d2, e1, e2, hm⟩ := moved_eq a inp d0
  have g2 : d2.get! j = d0.get! j := by
    rw [e2, g_w8 d1 21088 _ j (by omega), e1, g_w8 d0 160 _ j (by omega)]
  rw [hm]
  split
  · exact g2
  · rw [g_w8 _ 21008 _ j (by omega), g_w8 _ 80 _ j (by omega)]
    exact g2

theorem moved_amount (a : UInt64) (inp d0 : ByteArray) (hs : 21096 ≤ d0.size) :
    rd .b8 (moved a inp d0) 21088 = rd .b8 d0 21088 + a := by
  obtain ⟨d1, d2, e1, e2, hm⟩ := moved_eq a inp d0
  have s1 : d1.size = d0.size := by rw [e1, size_writeBytesLE]
  have g2 : rd .b8 d2 21088 = rd .b8 d0 21088 + a := by
    rw [e2, rd8_write8 d1 21088 _ (by omega), e1, r64_w8 d0 160 _ 21088 (by omega)]
  rw [hm]
  split
  · exact g2
  · rw [r64_w8 _ 21008 _ 21088 (by omega), r64_w8 _ 80 _ 21088 (by omega)]
    exact g2

theorem moved_lam (a : UInt64) (inp d0 : ByteArray) (hs : 21096 ≤ d0.size) :
    (rd .b1 d0 205 ≠ 1 → rd .b8 (moved a inp d0) 21008 = rd .b8 d0 21008) ∧
    (rd .b1 d0 205 = 1 → rd .b8 (moved a inp d0) 21008 = rd .b8 d0 21008 + a) := by
  obtain ⟨d1, d2, e1, e2, hm⟩ := moved_eq a inp d0
  have s1 : d1.size = d0.size := by rw [e1, size_writeBytesLE]
  have s2 : d2.size = d0.size := by rw [e2, size_writeBytesLE, s1]
  have h205 : rd .b1 d2 205 = rd .b1 d0 205 := by
    show (d2.get! 205).toUInt64 = (d0.get! 205).toUInt64
    rw [e2, g_w8 d1 21088 _ 205 (by omega), e1, g_w8 d0 160 _ 205 (by omega)]
  have g2 : rd .b8 d2 21008 = rd .b8 d0 21008 := by
    rw [e2, r64_w8 d1 21088 _ 21008 (by omega), e1, r64_w8 d0 160 _ 21008 (by omega)]
  have s3 : 21008 + 8 ≤ (writeBytesLE d2 80 .b8 (rd .b8 d2 80 - a)).size := by
    rw [size_writeBytesLE, s2]; omega
  constructor
  · intro hne
    have hne2 : rd .b1 d2 205 ≠ 1 := by rw [h205]; exact hne
    rw [hm, if_pos hne2]
    exact g2
  · intro he
    have he2 : ¬ rd .b1 d2 205 ≠ 1 := by rw [h205]; exact fun h => h he
    rw [hm, if_neg he2, rd8_write8 (writeBytesLE d2 80 .b8 (rd .b8 d2 80 - a)) 21008 _ s3,
      r64_w8 d2 80 _ 21008 (by omega), g2]

def After (a : UInt64) (inp d : ByteArray) : Prop :=
  ∃ d0, (d0 = inp ∨ d0 = delegateUsed a inp) ∧ ((a = 0 ∧ d = d0) ∨ (a ≠ 0 ∧ d = moved a inp d0))

abbrev QF (a : UInt64) (inp : ByteArray) : UInt64 → ByteArray → Prop := fun r d => r = 0 ∧ After a inp d

theorem finish_after (a : UInt64) (inp d0 : ByteArray) (h0 : d0 = inp ∨ d0 = delegateUsed a inp) :
    OkImp (QF a inp) (finish a inp d0) := by
  unfold finish
  exact OkImp.ite' (fun hz => OkImp.ite (OkImp.ok (Q := QF a inp) ⟨rfl, d0, h0, .inl ⟨hz, rfl⟩⟩) OkImp.err)
    (fun hnz => OkImp.ok (Q := QF a inp) ⟨rfl, d0, h0, .inr ⟨hnz, rfl⟩⟩)

theorem spend_after (a : UInt64) (inp : ByteArray) : OkImp (QF a inp) (delegateSpend a inp) := by
  unfold delegateSpend
  exact OkImp.ite OkImp.err (finish_after a inp (delegateUsed a inp) (.inr rfl))

theorem finish_ends (a : UInt64) (inp d0 : ByteArray) : Ends (finish a inp d0) := by
  unfold finish
  exact Ends.ite (Ends.ite (Ends.ok _ _) (Ends.err _ _)) (Ends.ok _ _)

theorem spend_ends (a : UInt64) (inp : ByteArray) : Ends (delegateSpend a inp) := by
  unfold delegateSpend
  exact Ends.ite (Ends.err _ _) (finish_ends a inp _)

structure Facts (a : UInt64) (inp d : ByteArray) : Prop where

  get : ∀ j, (j < 80 ∨ 88 ≤ j) → (j < 160 ∨ 169 ≤ j) → (j < 217 ∨ 225 ≤ j) → (j < 21008 ∨ 21016 ≤ j) →
    (j < 21088 ∨ 21096 ≤ j) → d.get! j = inp.get! j
  shape :
    (a = 0 ∧ rd .b8 d 21088 = rd .b8 inp 21088 ∧ rd .b8 d 21008 = rd .b8 inp 21008) ∨
    (rd .b8 d 21088 = rd .b8 inp 21088 + a ∧ rd .b8 d 21008 = rd .b8 inp 21008 ∧ rd .b1 inp 205 ≠ 1) ∨
    (rd .b8 d 21088 = rd .b8 inp 21088 + a ∧ rd .b8 d 21008 = rd .b8 inp 21008 + a ∧ rd .b1 inp 205 = 1)

theorem facts_of_after {a : UInt64} {inp d : ByteArray} (hs : 21096 ≤ inp.size) (h : After a inp d) :
    Facts a inp d := by
  obtain ⟨d0, h0, hd⟩ := h
  have g0 : ∀ j, (j < 168 ∨ 169 ≤ j) → (j < 217 ∨ 225 ≤ j) → d0.get! j = inp.get! j := by
    intro j h1 h2
    rcases h0 with h0 | h0
    · rw [h0]
    · rw [h0]; exact used_get a inp j h1 h2
  have s0 : d0.size = inp.size := by
    rcases h0 with h0 | h0
    · rw [h0]
    · rw [h0]; exact used_size a inp
  have w0 : ∀ j, (j + 8 ≤ 168 ∨ 169 ≤ j) → (j + 8 ≤ 217 ∨ 225 ≤ j) → rd .b8 d0 j = rd .b8 inp j :=
    fun j h1 h2 => r64_congr d0 inp j (fun i i1 i2 => g0 i (by omega) (by omega))
  have b205 : rd .b1 d0 205 = rd .b1 inp 205 := by
    show (d0.get! 205).toUInt64 = (inp.get! 205).toUInt64
    rw [g0 205 (by omega) (by omega)]
  rcases hd with ⟨hz, hd⟩ | ⟨_, hd⟩
  · rw [hd]
    exact ⟨fun j _ h2 h3 _ _ => g0 j (by omega) (by omega),
      .inl ⟨hz, w0 21088 (by omega) (by omega), w0 21008 (by omega) (by omega)⟩⟩
  · rw [hd]
    have hm := moved_amount a inp d0 (by rw [s0]; exact hs)
    have hl := moved_lam a inp d0 (by rw [s0]; exact hs)
    refine ⟨fun j h1 h2 h3 h4 h5 => ?_, ?_⟩
    · rw [moved_get a inp d0 j h1 (by omega) h4 h5]
      exact g0 j (by omega) (by omega)
    · by_cases hc : rd .b1 inp 205 = 1
      · exact .inr (.inr ⟨by rw [hm, w0 21088 (by omega) (by omega)],
          by rw [hl.2 (by rw [b205]; exact hc), w0 21008 (by omega) (by omega)], hc⟩)
      · exact .inr (.inl ⟨by rw [hm, w0 21088 (by omega) (by omega)],
          by rw [hl.1 (by rw [b205]; exact hc), w0 21008 (by omega) (by omega)], hc⟩)

end Bytes.Move
