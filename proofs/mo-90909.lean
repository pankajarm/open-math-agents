import OMAStatements.S_mo_90909
import Mathlib.Analysis.InnerProductSpace.Continuous

open OMA.S_mo_90909

theorem OMA.solution : type_of% @OMA.S_mo_90909.main := by
  intro H _ _ S hS δ hδ0 hδ1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x hx y hy a b ha hb hab
    obtain ⟨hx1, hx2⟩ := hx
    obtain ⟨hy1, hy2⟩ := hy
    refine ⟨?_, ?_⟩
    · calc ‖a • x + b • y‖ ≤ ‖a • x‖ + ‖b • y‖ := norm_add_le _ _
        _ = a * ‖x‖ + b * ‖y‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
        _ ≤ a * 1 + b * 1 := by gcongr
        _ = 1 := by rw [mul_one, mul_one, hab]
    · intro c hc
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
      calc |a * inner ℝ x c + b * inner ℝ y c| ≤ |a * inner ℝ x c| + |b * inner ℝ y c| :=
            abs_add_le _ _
        _ = a * |inner ℝ x c| + b * |inner ℝ y c| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        _ ≤ a * (1 - δ) + b * (1 - δ) := by
          gcongr
          · exact hx2 c hc
          · exact hy2 c hc
        _ = 1 - δ := by rw [← add_mul, hab, one_mul]
  · rintro x ⟨hx1, hx2⟩
    refine ⟨by rwa [norm_neg], fun c hc => ?_⟩
    rw [inner_neg_left, abs_neg]
    exact hx2 c hc
  · have : truncBall S δ = {x | ‖x‖ ≤ 1} ∩ ⋂ c ∈ S, {x : H | |inner ℝ x c| ≤ 1 - δ} := by
      ext x
      simp [truncBall]
    rw [this]
    exact (isClosed_le continuous_norm continuous_const).inter
      (isClosed_biInter fun c _ =>
        isClosed_le ((continuous_id.inner continuous_const).abs) continuous_const)
  · intro x hx
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    refine ⟨by linarith, fun c hc => ?_⟩
    calc |inner ℝ x c| ≤ ‖x‖ * ‖c‖ := abs_real_inner_le_norm x c
      _ = ‖x‖ := by rw [hS c hc, mul_one]
      _ ≤ 1 - δ := hx
  · intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hx.1
