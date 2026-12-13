import OMAStatements.S_mo_453664
import Mathlib

-- Credit: @pankajarm

open MeasureTheory ProbabilityTheory

theorem OMA.X207w1.gauss_Ici_pos (v : NNReal) (hv : v ≠ 0) (a : ℝ) :
    0 < ((gaussianReal 0 v) (Set.Ici a)).toReal := by
  apply ENNReal.toReal_pos _ (measure_ne_top _ _)
  intro h0
  have := gaussianReal_absolutelyContinuous' 0 hv h0
  simp at this

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_453664.main) := by
  rintro ⟨R, hR, h⟩
  set t₁ : ℝ := R + 1
  have ht₁ : (Real.toNNReal t₁) ≠ 0 := by
    simp only [t₁, ne_eq, Real.toNNReal_eq_zero, not_le]; linarith
  have hd : Real.toNNReal (R + 2 - t₁) = 1 := by
    simp only [t₁]; rw [show R + 2 - (R + 1) = 1 by ring]; simp
  set μ1 := gaussianReal 0 (Real.toNNReal t₁)
  set μ2 := gaussianReal 0 (Real.toNNReal (R + 2 - t₁))
  set c : ℝ := (μ1 (Set.Ici t₁)).toReal * (μ2 (Set.Ici 1)).toReal
  have hc : 0 < c := by
    apply mul_pos (OMA.X207w1.gauss_Ici_pos _ ht₁ _)
    apply OMA.X207w1.gauss_Ici_pos; rw [hd]; exact one_ne_zero
  set ε : ℝ := min 1 (c / 2)
  have hε : 0 < ε := lt_min one_pos (half_pos hc)
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hεc : ε ≤ c / 2 := min_le_right _ _
  have key := h t₁ (R + 2) t₁ (t₁ + ε) (by linarith) (by linarith) (by linarith) (by linarith)
  have hsub : (Set.Ici t₁ ×ˢ Set.Ici (1 : ℝ)) ⊆ {p : ℝ × ℝ | t₁ ≤ p.1 ∧ t₁ + ε ≤ p.1 + p.2} := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    simp only [Set.mem_Ici] at hx hy
    exact ⟨hx, by linarith⟩
  have hlow : c ≤ ((μ1.prod μ2) {p : ℝ × ℝ | t₁ ≤ p.1 ∧ t₁ + ε ≤ p.1 + p.2}).toReal := by
    have := measure_mono (μ := μ1.prod μ2) hsub
    rw [Measure.prod_prod] at this
    simp only [c, ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (measure_ne_top _ _) this
  have hup : (2 * Real.pi) ^ (-(1 : ℝ)) *
          (t₁ * (R + 2 - t₁)) ^ (-(1 / 2 : ℝ)) *
          ((t₁ / t₁) * ((R + 2 - t₁) / (t₁ + ε - t₁)))⁻¹ *
          Real.exp (-(1 / 2 : ℝ) * (t₁ ^ 2 / t₁ + (t₁ + ε - t₁) ^ 2 / (R + 2 - t₁))) ≤ ε := by
    have e1 : R + 2 - t₁ = 1 := by simp only [t₁]; ring
    have e2 : t₁ + ε - t₁ = ε := by ring
    have ht : t₁ ≠ 0 := by simp only [t₁]; linarith
    rw [e1, e2, div_self ht, one_mul, mul_one, show (1 / ε)⁻¹ = ε by simp]
    have a1 : (2 * Real.pi) ^ (-(1 : ℝ)) ≤ 1 := by
      apply Real.rpow_le_one_of_one_le_of_nonpos _ (by norm_num)
      nlinarith [Real.pi_gt_three]
    have a2 : t₁ ^ (-(1 / 2 : ℝ)) ≤ 1 := by
      apply Real.rpow_le_one_of_one_le_of_nonpos _ (by norm_num)
      simp only [t₁]; linarith
    have a3 : Real.exp (-(1 / 2 : ℝ) * (t₁ ^ 2 / t₁ + ε ^ 2 / 1)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have : 0 ≤ t₁ ^ 2 / t₁ + ε ^ 2 / 1 := by
        have : 0 < t₁ := by simp only [t₁]; linarith
        positivity
      linarith
    have b1 : 0 ≤ (2 * Real.pi) ^ (-(1 : ℝ)) := by positivity
    have b2 : 0 ≤ t₁ ^ (-(1 / 2 : ℝ)) := by
      apply Real.rpow_nonneg; simp only [t₁]; linarith
    have b3 : 0 ≤ Real.exp (-(1 / 2 : ℝ) * (t₁ ^ 2 / t₁ + ε ^ 2 / 1)) := (Real.exp_pos _).le
    calc (2 * Real.pi) ^ (-(1 : ℝ)) * t₁ ^ (-(1 / 2 : ℝ)) * ε *
          Real.exp (-(1 / 2 : ℝ) * (t₁ ^ 2 / t₁ + ε ^ 2 / 1))
        ≤ 1 * 1 * ε * 1 := by gcongr
      _ = ε := by ring
  have := le_trans hlow (le_trans key hup)
  linarith
