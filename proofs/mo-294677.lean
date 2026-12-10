import OMAStatements.S_mo_294677
import Mathlib

namespace OMA.W213b

noncomputable def pm (s : ℝ) : Matrix.SpecialLinearGroup (Fin 3) ℝ :=
  ⟨!![1, s, 0; 0, 1, 0; 0, 0, 1], by simp [Matrix.det_fin_three]⟩

noncomputable def ym (s : ℝ) (hs : s ≠ 0) : Matrix.SpecialLinearGroup (Fin 3) ℝ :=
  ⟨!![s, 0, 0; 0, 1, 0; 0, 0, s⁻¹], by simp [Matrix.det_fin_three, hs]⟩

lemma pm_cont : Continuous pm := by
  apply Continuous.subtype_mk
  refine continuous_pi fun i => continuous_pi fun j => ?_
  fin_cases i <;> fin_cases j <;> simp <;> fun_prop

lemma key (s : ℝ) (hs : s ≠ 0) : pm s * ym s hs = ym s hs * pm 1 := by
  apply Subtype.ext
  change !![1, s, 0; 0, 1, 0; 0, 0, 1] * !![s, 0, 0; 0, 1, 0; 0, 0, s⁻¹] =
    !![s, 0, 0; 0, 1, 0; 0, 0, s⁻¹] * !![(1 : ℝ), 1, 0; 0, 1, 0; 0, 0, 1]
  simp [Matrix.mul_fin_three]

lemma pm_zero : pm 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pm]

lemma pm_one_ne : pm 1 ≠ 1 := by
  intro h
  have := congrArg (fun g : Matrix.SpecialLinearGroup (Fin 3) ℝ => (g : Matrix (Fin 3) (Fin 3) ℝ) 0 1) h
  simp [pm] at this

end OMA.W213b

open OMA.W213b in
theorem OMA.solution : type_of% @OMA.S_mo_294677.main := by
  intro d hc hnn hsep hinv
  refine ⟨d (pm 1) 1, ?_, ?_⟩
  · exact lt_of_le_of_ne (hnn _ _) (fun h => pm_one_ne ((hsep _ _).1 h.symm))
  · intro ε hε
    have hcont : Continuous (fun s : ℝ => d (pm s) 1) := hc.comp pm_cont
    have h0 : d (pm 0) 1 = 0 := by rw [pm_zero]; exact (hsep _ _).2 rfl
    obtain ⟨δ, hδ, hball⟩ := Metric.continuous_iff.1 hcont 0 ε hε
    have hδ2 : (0 : ℝ) < δ / 2 := by positivity
    have hs : δ / 2 ≠ 0 := hδ2.ne'
    refine ⟨pm (δ / 2), ym (δ / 2) hs, ?_, ?_⟩
    · have := hball (δ / 2) (by rw [Real.dist_eq, sub_zero, abs_of_pos hδ2]; linarith)
      rw [h0, Real.dist_eq, sub_zero] at this
      exact lt_of_abs_lt this
    · rw [key]
      have := hinv (pm 1) 1 (ym (δ / 2) hs)
      rw [mul_one] at this
      exact this

