import OMAStatements.S_mo_458760
import Mathlib
-- Credit: @pankajarm

theorem x214w7_ends (L L' : ℝ) (hL : 0 < L) (f : Set.Icc (0 : ℝ) L → Set.Icc (0 : ℝ) L')
    (hm : Monotone f) (hs : Function.Surjective f) :
    (f ⟨0, by simp [hL.le]⟩ : ℝ) = 0 ∧ (f ⟨L, by simp [hL.le]⟩ : ℝ) = L' := by
  have hL' : 0 ≤ L' := by
    have := (f ⟨0, by simp [hL.le]⟩).2
    exact this.1.trans this.2
  constructor
  · obtain ⟨a, ha⟩ := hs ⟨0, by simp [hL']⟩
    have h1 : f ⟨0, by simp [hL.le]⟩ ≤ f a := hm (Subtype.coe_le_coe.mp a.2.1)
    have h2 : ((f ⟨0, by simp [hL.le]⟩ : ℝ)) ≤ (f a : ℝ) := h1
    rw [ha] at h2
    exact le_antisymm h2 (f _).2.1
  · obtain ⟨a, ha⟩ := hs ⟨L', by simp [hL']⟩
    have h1 : f a ≤ f ⟨L, by simp [hL.le]⟩ := hm (Subtype.coe_le_coe.mp a.2.2)
    have h2 : (f a : ℝ) ≤ ((f ⟨L, by simp [hL.le]⟩ : ℝ)) := h1
    rw [ha] at h2
    exact le_antisymm (f _).2.2 h2

theorem OMA.solution : type_of% @OMA.S_mo_458760.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro L _
    exact ⟨continuous_id, monotone_id, Function.surjective_id⟩
  · intro L L' L'' _ _ _ f g hf hg
    exact ⟨hg.1.comp hf.1, hg.2.1.comp hf.2.1, hg.2.2.comp hf.2.2⟩
  · intro L L' hL hL'
    refine ⟨fun t => ⟨(t : ℝ) * (L' / L), ?_, ?_⟩, ?_, ?_, ?_⟩
    · exact mul_nonneg t.2.1 (by positivity)
    · have := t.2.2
      calc (t : ℝ) * (L' / L) ≤ L * (L' / L) := mul_le_mul_of_nonneg_right this (by positivity)
        _ = L' := by field_simp
    · exact (continuous_subtype_val.mul continuous_const).subtype_mk _
    · intro a b hab
      show (a : ℝ) * (L' / L) ≤ (b : ℝ) * (L' / L)
      exact mul_le_mul_of_nonneg_right hab (by positivity)
    · intro y
      refine ⟨⟨(y : ℝ) * (L / L'), mul_nonneg y.2.1 (by positivity), ?_⟩, ?_⟩
      · calc (y : ℝ) * (L / L') ≤ L' * (L / L') := mul_le_mul_of_nonneg_right y.2.2 (by positivity)
          _ = L := by field_simp
      · apply Subtype.ext
        show (y : ℝ) * (L / L') * (L' / L) = y
        field_simp
  · intro L L' hL hL' f g hf hg s hs0 hs1
    have hmem : ∀ t : Set.Icc (0 : ℝ) L, (1 - s) * (f t : ℝ) + s * (g t : ℝ) ∈ Set.Icc (0 : ℝ) L' := by
      intro t
      have := (f t).2; have := (g t).2
      simp only [Set.mem_Icc] at *
      constructor
      · nlinarith
      · nlinarith
    refine ⟨fun t => ⟨_, hmem t⟩, ⟨?_, ?_, ?_⟩, fun t => rfl⟩
    · exact (((continuous_const.mul (continuous_subtype_val.comp hf.1)).add
        (continuous_const.mul (continuous_subtype_val.comp hg.1)))).subtype_mk _
    · intro a b hab
      have h1 : (f a : ℝ) ≤ f b := hf.2.1 hab
      have h2 : (g a : ℝ) ≤ g b := hg.2.1 hab
      show (1 - s) * (f a : ℝ) + s * (g a : ℝ) ≤ (1 - s) * (f b : ℝ) + s * (g b : ℝ)
      nlinarith
    · intro y
      obtain ⟨f0, fL⟩ := x214w7_ends L L' hL f hf.2.1 hf.2.2
      obtain ⟨g0, gL⟩ := x214w7_ends L L' hL g hg.2.1 hg.2.2
      set H : ℝ → ℝ := fun x => (1 - s) * (f (Set.projIcc 0 L hL.le x) : ℝ) +
        s * (g (Set.projIcc 0 L hL.le x) : ℝ) with hH
      have hc : Continuous H :=
        (continuous_const.mul (continuous_subtype_val.comp (hf.1.comp continuous_projIcc))).add
          (continuous_const.mul (continuous_subtype_val.comp (hg.1.comp continuous_projIcc)))
      have hH0 : H 0 = 0 := by
        simp only [hH, Set.projIcc_left]; rw [f0, g0]; ring
      have hHL : H L = L' := by
        simp only [hH, Set.projIcc_right]; rw [fL, gL]; ring
      have := intermediate_value_Icc hL.le hc.continuousOn
      rw [hH0, hHL] at this
      obtain ⟨x, hx, hxy⟩ := this y.2
      refine ⟨Set.projIcc 0 L hL.le x, Subtype.ext ?_⟩
      exact hxy
