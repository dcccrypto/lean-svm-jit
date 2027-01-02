import Bytes.TransferCheckedSelfSpec

open LeanSvmJit.Sbpf Bytes Bytes.Token Bytes.Move

namespace Bytes.TransferCheckedSelf

set_option maxRecDepth 65536

theorem signed_pass {Q : UInt64 → ByteArray → Prop} (inp : ByteArray) (k : Res)
    (hk : TransferChecked.OkImp Q k) : TransferChecked.OkImp Q (signed inp k) := by
  unfold signed
  exact TransferChecked.OkImp.ite TransferChecked.OkImp.err hk

theorem spec_tail {Q : UInt64 → ByteArray → Prop} (inp : ByteArray)
    (h : TransferChecked.OkImp Q
      (if rd .b1 inp 168 = 1 ∧ key inp 172 = key inp 16 then delegatePath inp else ownerPath inp)) :
    TransferChecked.OkImp Q (transferCheckedSelfSpec inp) := by
  unfold transferCheckedSelfSpec
  iterate 10 (apply TransferChecked.OkImp.ite TransferChecked.OkImp.err)
  apply TransferChecked.OkImp.ite (TransferChecked.OkImp.ite TransferChecked.OkImp.err TransferChecked.OkImp.err)
  apply TransferChecked.OkImp.ite TransferChecked.OkImp.err
  exact h

theorem after_of_ok {inp : ByteArray} {r : UInt64} {d : ByteArray} (h : transferCheckedSelfSpec inp = .ok r d) :
    r = 0 ∧ After (amount inp) inp d := by
  have hd : TransferChecked.OkImp (QF (amount inp) inp) (delegatePath inp) := by
    unfold delegatePath
    exact signed_pass inp _ (spend_after (amount inp) inp)
  have ho : TransferChecked.OkImp (QF (amount inp) inp) (ownerPath inp) := by
    unfold ownerPath
    exact TransferChecked.OkImp.ite TransferChecked.OkImp.err
      (signed_pass inp _ (finish_after (amount inp) inp inp (.inl rfl)))
  exact (spec_tail inp (TransferChecked.OkImp.ite hd ho)).imp r d h

structure AuthFact (inp : ByteArray) : Prop where
  who : key inp 128 = key inp 16 ∨ (rd .b1 inp 168 = 1 ∧ key inp 172 = key inp 16)
  how : rd .b1 inp 9 ≠ 0

theorem signed_fact (inp : ByteArray) (k : Res) {r : UInt64} {d : ByteArray} (h : signed inp k = .ok r d) :
    rd .b1 inp 9 ≠ 0 := by
  intro hs
  unfold signed at h
  rw [if_pos hs] at h
  cases h

theorem auth_of_ok {inp : ByteArray} {r : UInt64} {d : ByteArray} (h : transferCheckedSelfSpec inp = .ok r d) :
    AuthFact inp := by
  have hd : (rd .b1 inp 168 = 1 ∧ key inp 172 = key inp 16) →
      TransferChecked.OkImp (fun _ _ => AuthFact inp) (delegatePath inp) := by
    intro hc
    refine ⟨fun r d h => ?_⟩
    unfold delegatePath at h
    exact ⟨.inr hc, signed_fact inp _ h⟩
  have ho : TransferChecked.OkImp (fun _ _ => AuthFact inp) (ownerPath inp) := by
    refine ⟨fun r d h => ?_⟩
    unfold ownerPath at h
    by_cases hk : key inp 128 ≠ key inp 16
    · rw [if_pos hk] at h
      cases h
    · rw [if_neg hk] at h
      exact ⟨.inl (Classical.byContradiction hk), signed_fact inp _ h⟩
  exact (spec_tail inp (TransferChecked.OkImp.ite' hd (fun _ => ho))).imp r d h

theorem funds_of_ok {inp : ByteArray} {r : UInt64} {d : ByteArray} (h : transferCheckedSelfSpec inp = .ok r d) :
    ¬ rd .b8 inp 160 < amount inp := by
  have H : TransferChecked.OkImp (fun _ _ => ¬ rd .b8 inp 160 < amount inp) (transferCheckedSelfSpec inp) := by
    unfold transferCheckedSelfSpec
    iterate 7 (apply TransferChecked.OkImp.ite TransferChecked.OkImp.err)
    apply TransferChecked.OkImp.ite' (fun _ => TransferChecked.OkImp.err)
    intro hn
    exact ⟨fun _ _ _ => hn⟩
  exact H.imp r d h

theorem spec_ends (inp : ByteArray) : TransferChecked.Ends (transferCheckedSelfSpec inp) := by
  have hs : ∀ k, TransferChecked.Ends k → TransferChecked.Ends (signed inp k) := by
    intro k hk
    unfold signed
    exact TransferChecked.Ends.ite (TransferChecked.Ends.err _ _) hk
  have hd : TransferChecked.Ends (delegatePath inp) := by
    unfold delegatePath
    exact hs _ (spend_ends (amount inp) inp)
  have ho : TransferChecked.Ends (ownerPath inp) := by
    unfold ownerPath
    exact TransferChecked.Ends.ite (TransferChecked.Ends.err _ _) (hs _ (finish_ends (amount inp) inp inp))
  unfold transferCheckedSelfSpec
  iterate 10 (apply TransferChecked.Ends.ite (TransferChecked.Ends.err _ _))
  apply TransferChecked.Ends.ite (TransferChecked.Ends.ite (TransferChecked.Ends.err _ _) (TransferChecked.Ends.err _ _))
  apply TransferChecked.Ends.ite (TransferChecked.Ends.err _ _)
  exact TransferChecked.Ends.ite hd ho

end Bytes.TransferCheckedSelf
