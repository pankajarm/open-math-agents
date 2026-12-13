import OMAStatements.S_mo_227488
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_227488

theorem x202w7_b (r t : ℝ) :
    HasDerivAt (fun t' => bProfile r t') (Real.sqrt (1 - r ^ 2 * Real.sin t ^ 2)) t := by
  have hc : Continuous (fun s : ℝ => Real.sqrt (1 - r ^ 2 * Real.sin s ^ 2)) := by fun_prop
  exact (hc.integral_hasStrictDerivAt 0 t).hasDerivAt

theorem OMA.solution : type_of% @OMA.S_mo_227488.main := by
  intro r hr0 hr1 t θ
  refine ⟨(-(r * Real.sin t) * Real.cos θ, -(r * Real.sin t) * Real.sin θ,
      Real.sqrt (1 - r ^ 2 * Real.sin t ^ 2)),
    (-(r * Real.cos t * Real.sin θ), r * Real.cos t * Real.cos θ, 0), ?_, ?_, ?_, ?_, ?_⟩
  · have ha : HasDerivAt (fun t' => aProfile r t') (-(r * Real.sin t)) t := by
      have := (Real.hasDerivAt_cos t).const_mul r
      simpa [aProfile, mul_neg] using this
    exact (ha.mul_const _).prodMk ((ha.mul_const _).prodMk (x202w7_b r t))
  · have h1 : HasDerivAt (fun θ' => aProfile r t * Real.cos θ')
        (-(r * Real.cos t * Real.sin θ)) θ := by
      have := (Real.hasDerivAt_cos θ).const_mul (aProfile r t)
      simpa [aProfile, mul_neg] using this
    have h2 : HasDerivAt (fun θ' => aProfile r t * Real.sin θ')
        (r * Real.cos t * Real.cos θ) θ := by
      have := (Real.hasDerivAt_sin θ).const_mul (aProfile r t)
      simpa [aProfile] using this
    exact h1.prodMk (h2.prodMk (hasDerivAt_const θ (bProfile r t)))
  · have hnn : 0 ≤ 1 - r ^ 2 * Real.sin t ^ 2 := by
      have hs : Real.sin t ^ 2 ≤ 1 := Real.sin_sq_le_one t
      have hr2 : r ^ 2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg (Real.sin t), sq_nonneg r]
    simp only
    rw [Real.sq_sqrt hnn]
    have := Real.sin_sq_add_cos_sq θ
    linear_combination (r * Real.sin t) ^ 2 * this
  · simp only; ring
  · simp only
    have := Real.sin_sq_add_cos_sq θ
    linear_combination (r * Real.cos t) ^ 2 * this
