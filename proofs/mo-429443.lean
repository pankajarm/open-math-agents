import OMAStatements.S_mo_429443
import Mathlib

theorem exp_not_uc : ¬ UniformContinuous Real.exp := by
  intro h
  rw [Metric.uniformContinuous_iff] at h
  obtain ⟨δ, hδ, hh⟩ := h 1 one_pos
  have hd2 : 0 < Real.exp (δ / 2) - 1 := by
    have := Real.add_one_lt_exp (show δ / 2 ≠ 0 by positivity); linarith
  obtain ⟨x, hx⟩ : ∃ x : ℝ, 1 / (Real.exp (δ / 2) - 1) < Real.exp x :=
    ⟨Real.log (1 / (Real.exp (δ / 2) - 1)) + 1, by
      rw [Real.exp_add, Real.exp_log (by positivity)]
      have : (1:ℝ) < Real.exp 1 := by
        have := Real.add_one_lt_exp (show (1:ℝ) ≠ 0 by norm_num); linarith
      have hp : 0 < 1 / (Real.exp (δ / 2) - 1) := by positivity
      nlinarith⟩
  have := hh (a := x + δ / 2) (b := x) (by
    rw [Real.dist_eq]; simp [abs_of_pos (half_pos hδ)]; linarith)
  rw [Real.dist_eq, Real.exp_add, abs_of_nonneg (by
    have := Real.exp_pos x
    nlinarith)] at this
  rw [div_lt_iff₀ hd2] at hx
  nlinarith

theorem exp_l1 : (UniformSpace.comap Real.exp (inferInstance : UniformSpace ℝ)).toTopologicalSpace
    = (inferInstance : UniformSpace ℝ).toTopologicalSpace :=
  Real.isOpenEmbedding_exp.eq_induced.symm

theorem exp_l2 : UniformSpace.comap Real.exp (inferInstance : UniformSpace ℝ)
    ≠ (inferInstance : UniformSpace ℝ) := by
  intro heq
  apply exp_not_uc
  have := @uniformContinuous_comap ℝ ℝ Real.exp (inferInstance : UniformSpace ℝ)
  rw [heq] at this
  exact this

theorem OMA.solution : type_of% @OMA.S_mo_429443.main := by
  intro ordinary exponential
  exact ⟨exp_l1, exp_l2⟩
