import OMAStatements.S_mo_90909_c2
import Mathlib

namespace W90909

/-- A lower bound for the gauge from a lower bound on all admissible scalings. -/
theorem le_gauge_of_forall {E : Type} [AddCommGroup E] [Module ℝ E] {s : Set E} {x : E}
    {c r₀ : ℝ} (hr₀ : 0 < r₀) (hx₀ : r₀⁻¹ • x ∈ s)
    (h : ∀ r : ℝ, 0 < r → r⁻¹ • x ∈ s → c ≤ r) : c ≤ gauge s x := by
  rw [gauge_def']
  exact le_csInf ⟨r₀, hr₀, hx₀⟩ fun r hr => h r hr.1 hr.2

end W90909

open OMA.S_mo_90909_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_90909_c2.main := by
  intro H _ _ S hS δ hδ0 hδ1 a ha
  have hna : ‖a‖ = 1 := hS a ha
  have haa : @inner ℝ _ _ a a = 1 := by
    rw [real_inner_self_eq_norm_sq, hna]; norm_num
  have h1δ : 0 < 1 - δ := by linarith
  have hball : truncBall S δ ⊆ Metric.closedBall (0 : H) 1 := by
    intro x hx
    simpa using hx.1
  refine ⟨le_antisymm ?_ ?_, le_antisymm ?_ ?_⟩
  · -- `(1 - δ) • a` lies in the truncated ball
    apply gauge_le_of_mem (by positivity)
    refine ⟨(1 - δ) • a, ⟨?_, ?_⟩, ?_⟩
    · rw [norm_smul, hna, Real.norm_eq_abs, abs_of_pos h1δ]; linarith
    · intro b hb
      rw [inner_smul_left, abs_mul]
      have hcs : |@inner ℝ _ _ a b| ≤ 1 := by
        have := abs_real_inner_le_norm a b
        rwa [hna, hS b hb, one_mul] at this
      simp only [RCLike.conj_to_real, abs_of_pos h1δ]
      nlinarith [abs_nonneg (@inner ℝ _ _ a b)]
    · simp only [smul_smul]
      rw [one_div, inv_mul_cancel₀ h1δ.ne', one_smul]
  · -- any admissible scaling satisfies `r⁻¹ ≤ 1 - δ` by testing against `a` itself
    apply W90909.le_gauge_of_forall (r₀ := 1 / (1 - δ)) (by positivity)
    · refine ⟨?_, ?_⟩
      · rw [norm_smul, hna, one_div, inv_inv, Real.norm_eq_abs, abs_of_pos h1δ]; linarith
      · intro b hb
        rw [one_div, inv_inv, inner_smul_left, abs_mul]
        have hcs : |@inner ℝ _ _ a b| ≤ 1 := by
          have := abs_real_inner_le_norm a b
          rwa [hna, hS b hb, one_mul] at this
        simp only [RCLike.conj_to_real, abs_of_pos h1δ]
        nlinarith [abs_nonneg (@inner ℝ _ _ a b)]
    · intro r hr hmem
      have h2 := hmem.2 a ha
      rw [inner_smul_left, haa, RCLike.conj_to_real, mul_one, abs_of_pos (inv_pos.2 hr)] at h2
      rw [one_div]
      calc (1 - δ)⁻¹ ≤ (r⁻¹)⁻¹ := by
            exact inv_anti₀ (inv_pos.2 hr) h2
        _ = r := inv_inv r
  · -- `a` itself lies in the repaired ball
    apply gauge_le_one_of_mem
    exact subset_convexHull ℝ _ (Or.inr ⟨a, ha, Or.inl rfl⟩)
  · -- the repaired ball still lies in the Hilbert unit ball
    have hsub : repairedBall S δ ⊆ Metric.closedBall (0 : H) 1 := by
      apply convexHull_min _ (convex_closedBall _ _)
      rintro x (hx | ⟨b, hb, hxb | hxb⟩)
      · exact hball hx
      · simp [hxb, hS b hb]
      · simp [hxb, hS b hb]
    apply W90909.le_gauge_of_forall (r₀ := 1) one_pos
    · rw [inv_one, one_smul]
      exact subset_convexHull ℝ _ (Or.inr ⟨a, ha, Or.inl rfl⟩)
    · intro r hr hmem
      have h2 := hsub hmem
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, hna, mul_one, Real.norm_eq_abs,
        abs_of_pos (inv_pos.2 hr)] at h2
      have := (inv_le_one₀ hr).1 h2
      linarith
