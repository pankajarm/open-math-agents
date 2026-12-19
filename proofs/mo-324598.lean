import OMAStatements.S_mo_324598
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_324598.main := by
  intro X Y R A B T f hAB hA hB hT hAB' htr hkan hgood
  have step : ∀ i (g : X → Y), R.good (B i) (T i) g → OMA.S_mo_324598.Agree (A i) g f →
      ∃ g', (R.good (B (i+1)) (T (i+1)) g' ∧ OMA.S_mo_324598.Agree (A (i+1)) g' f) ∧
        OMA.S_mo_324598.Agree (B i) g' g := by
    intro i g hg hgf
    have hgw := R.widen _ _ _ _ hg (hT i)
    obtain ⟨h, hh, hhf, hhg⟩ := R.glue (A (i+1)) (B i) (T (i+1)) f g (hgood (i+1)) hgw
      (fun x ha hb => (hgf x (hAB' i x ha hb)).symm)
    have t1 := R.cobase (A i) (A (i+1)) (B i) (htr i) (hA i) (hAB' i)
    have t2 := R.cancel (A (i+1)) _ (B (i+1)) t1 (htr (i+1)) (by
      intro x hx
      rcases hx with hx | hx
      · exact hAB (i+1) x hx
      · exact hB i x hx)
    obtain ⟨g', hg', hg'h⟩ := R.fill _ _ _ h t2 (hkan (i+1)) hh
    refine ⟨g', ⟨hg', ?_⟩, ?_⟩
    · intro x hx
      rw [hg'h x (Or.inl hx), hhf x hx]
    · intro x hx
      rw [hg'h x (Or.inr hx), hhg x hx]
  obtain ⟨g0, hg0, hg0f⟩ := R.fill (A 0) (B 0) (T 0) f (htr 0) (hkan 0) (hgood 0)
  choose F hF hF' using step
  let seq : (n : ℕ) → {g : X → Y // R.good (B n) (T n) g ∧ OMA.S_mo_324598.Agree (A n) g f} :=
    fun n => Nat.rec ⟨g0, hg0, hg0f⟩
      (fun i s => ⟨F i s.1 s.2.1 s.2.2, hF i s.1 s.2.1 s.2.2⟩) n
  refine ⟨fun n => (seq n).1, fun i => ⟨(seq i).2.1, (seq i).2.2, ?_⟩⟩
  exact hF' i (seq i).1 (seq i).2.1 (seq i).2.2
