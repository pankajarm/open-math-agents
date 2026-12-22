import OMAStatements.S_mo_66613
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_66613.main := by
  intro ε hε m
  set F : ℝ → ℝ := fun x => ε / 2 * (1 + Real.sin (2 / ε * (x - 1 / 2))) with hF
  have hFc : ContDiff ℝ ⊤ F := by
    simp only [hF]; fun_prop
  refine ⟨fun x => (4*x*(1-x))^m * F x, ?_, ?_, ⟨F, hFc, fun x => rfl⟩, ?_⟩
  · have : ContDiff ℝ ⊤ (fun x : ℝ => (4*x*(1-x))^m) := by fun_prop
    exact this.mul hFc
  · intro x hx
    obtain ⟨h0, h1⟩ := hx
    have hp0 : 0 ≤ 4*x*(1-x) := by nlinarith
    have hp1 : 4*x*(1-x) ≤ 1 := by nlinarith [sq_nonneg (2*x-1)]
    have hq0 : 0 ≤ (4*x*(1-x))^m := pow_nonneg hp0 m
    have hq1 : (4*x*(1-x))^m ≤ 1 := pow_le_one₀ hp0 hp1
    have hs1 := Real.sin_le_one (2 / ε * (x - 1 / 2))
    have hs2 := Real.neg_one_le_sin (2 / ε * (x - 1 / 2))
    have hF0 : 0 ≤ F x := by simp only [hF]; nlinarith
    have hF1 : F x ≤ ε := by simp only [hF]; nlinarith
    refine ⟨mul_nonneg hq0 hF0, ?_⟩
    calc (4*x*(1-x))^m * F x ≤ 1 * F x := by gcongr
      _ ≤ ε := by linarith
  · have hp : HasDerivAt (fun x : ℝ => 4*x*(1-x)) (4*(1-1/2) + 4*(1/2)*(-1)) (1/2) := by
      have h1 : HasDerivAt (fun x : ℝ => 4*x) 4 (1/2) := by
        simpa using (hasDerivAt_id (1/2 : ℝ)).const_mul 4
      have h2 : HasDerivAt (fun x : ℝ => 1 - x) (-1) (1/2) := by
        simpa using (hasDerivAt_id (1/2 : ℝ)).const_sub 1
      exact h1.mul h2
    have hpm := hp.pow m
    have hs : HasDerivAt (fun x : ℝ => 2 / ε * (x - 1 / 2)) (2 / ε) (1/2) := by
      have := ((hasDerivAt_id (1/2 : ℝ)).sub_const (1/2)).const_mul (2 / ε)
      simp only [id, mul_one] at this
      exact this
    have hFd : HasDerivAt F (ε / 2 * (Real.cos (2 / ε * (1/2 - 1 / 2)) * (2 / ε))) (1/2) := by
      have := ((hs.sin).const_add 1).const_mul (ε / 2)
      simpa [hF] using this
    have hH := hpm.mul hFd
    have e : (fun x : ℝ => (4*x*(1-x))^m * F x) = ((fun x : ℝ => 4*x*(1-x))^m * F) := rfl
    rw [e, hH.deriv]
    have : (4:ℝ)*(1-1/2) + 4*(1/2)*(-1) = 0 := by norm_num
    rw [this]
    have hε' : ε ≠ 0 := hε.ne'
    simp only [sub_self, mul_zero, Real.cos_zero, mul_one, zero_add]
    have h4 : (4:ℝ) * (1/2) * (1 - 1/2) = 1 := by norm_num
    simp only [Pi.pow_apply, h4, one_pow, one_mul]
    field_simp
    nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
