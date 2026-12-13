import OMAStatements.S_mo_379113
import Mathlib
-- Credit: @pankajarm

theorem normCharOMA (ξ x : ℝ) : ‖Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ))‖ = 1 := by
  have : Complex.I * (ξ : ℂ) * (x : ℂ) = ((ξ * x : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

theorem OMA.solution : type_of% @OMA.S_mo_379113.main := by
  intro ξ
  refine ⟨normCharOMA ξ, fun h => ?_⟩
  have h2 := h.norm
  simp only [normCharOMA, norm_zero] at h2
  have := tendsto_nhds_unique h2 tendsto_const_nhds
  norm_num at this
