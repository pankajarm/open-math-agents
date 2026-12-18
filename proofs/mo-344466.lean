import OMAStatements.S_mo_344466

open MeasureTheory

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_344466.main) := by
  intro hmain
  have h1 : OMA.S_mo_344466.InBargmannSpace (fun _ : ℂ => (1 : ℂ)) := by
    refine ⟨analyticOnNhd_const, ?_⟩
    have hint : Integrable (fun z : ℂ => (1 + ‖z‖) ^ (-(3 : ℝ))) (volume : Measure ℂ) := by
      have hfin : (Module.finrank ℝ ℂ : ℝ) < (3 : ℝ) := by norm_num
      exact integrable_one_add_norm hfin
    refine (hint.const_mul 8).mono' ?_ (Filter.Eventually.of_forall fun z => ?_)
    · exact (continuous_const.mul (Real.continuous_exp.comp (continuous_norm.pow 2).neg)).aestronglyMeasurable
    · simp only [norm_one, one_pow, one_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
      have hpos : 0 < 1 + ‖z‖ := by positivity
      rw [Real.exp_neg, Real.rpow_neg hpos.le, ← div_eq_mul_inv,
        inv_le_iff_one_le_mul₀ (Real.exp_pos _), div_mul_eq_mul_div,
        one_le_div (Real.rpow_pos_of_pos hpos _)]
      have hpow : (1 + ‖z‖) ^ (3 : ℝ) = (1 + ‖z‖) ^ (3 : ℕ) := by norm_cast
      rw [hpow]
      have hexp : 1 + ‖z‖ ^ 2 + (‖z‖ ^ 2) ^ 2 / 2 ≤ Real.exp (‖z‖ ^ 2) := by
        have hsum := Real.sum_le_exp_of_nonneg (sq_nonneg ‖z‖) 3
        simp [Finset.sum_range_succ, Nat.factorial] at hsum
        linarith
      have hz : 0 ≤ ‖z‖ := norm_nonneg z
      nlinarith [sq_nonneg (‖z‖ - 1), sq_nonneg (‖z‖ ^ 2 - 2 * ‖z‖)]
  have h2 : OMA.S_mo_344466.SolvesHermite 0 (fun _ : ℂ => (1 : ℂ)) := by
    intro z
    simp [deriv_const]
  have hzero : (fun _ : ℂ => (1 : ℂ)) = 0 := hmain 0 (fun _ : ℂ => (1 : ℂ)) h1 h2
  have h01 : (1 : ℂ) = 0 := congrFun hzero 0
  exact one_ne_zero h01
