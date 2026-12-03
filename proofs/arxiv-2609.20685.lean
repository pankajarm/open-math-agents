import OMAStatements.S_arxiv_2609_20685

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_20685.main := by
  intro N hN s ω hs hω u v hu hv
  have hN_nonneg : (0 : ℝ) ≤ (N : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg N)
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  refine mul_le_mul_of_nonneg_left ?_ hN_nonneg
  calc ‖∑ i : Fin N, ((s i / (ω ^ 2 - s i ^ 2) : ℝ) : ℂ) * inner ℂ (u i) (v i)‖
      ≤ ∑ i : Fin N, ‖((s i / (ω ^ 2 - s i ^ 2) : ℝ) : ℂ) * inner ℂ (u i) (v i)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ i : Fin N, ω / (ω ^ 2 - s i ^ 2) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hsi : 0 ≤ s i := hs i
        have hlt : s i < ω := hω i
        have hden : 0 < ω ^ 2 - s i ^ 2 := by nlinarith
        have hfrac_nonneg : 0 ≤ s i / (ω ^ 2 - s i ^ 2) := div_nonneg hsi hden.le
        have hcs : ‖inner ℂ (u i) (v i)‖ ≤ 1 := by
          calc ‖inner ℂ (u i) (v i)‖
              ≤ ‖u i‖ * ‖v i‖ := norm_inner_le_norm (u i) (v i)
            _ = 1 * 1 := by rw [hu.1 i, hv.1 i]
            _ = 1 := one_mul 1
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hfrac_nonneg]
        calc s i / (ω ^ 2 - s i ^ 2) * ‖inner ℂ (u i) (v i)‖
            ≤ s i / (ω ^ 2 - s i ^ 2) * 1 := mul_le_mul_of_nonneg_left hcs hfrac_nonneg
          _ = s i / (ω ^ 2 - s i ^ 2) := mul_one _
          _ ≤ ω / (ω ^ 2 - s i ^ 2) := div_le_div_of_nonneg_right hlt.le hden.le
