import OMAStatements.S_mo_376961
import Mathlib
-- Credit: @pankajarm

theorem OMA.x217w3_int376961 (α σ μ u : ℝ) (hα : 0 < α) (hμ : 0 < μ) :
    ∫ s in Set.Ioi (0 : ℝ), |Real.exp (-μ * s) * σ * u| ^ α = |σ * u| ^ α / (α * μ) := by
  have hpt : ∀ s : ℝ, |Real.exp (-μ * s) * σ * u| ^ α =
      Real.exp (-(α * μ) * s) * |σ * u| ^ α := by
    intro s
    rw [mul_assoc, abs_mul, Real.abs_exp, Real.mul_rpow (Real.exp_pos _).le (abs_nonneg _),
      ← Real.exp_mul]
    congr 2
    ring
  simp_rw [hpt]
  rw [MeasureTheory.integral_mul_const, integral_exp_mul_Ioi (by nlinarith) 0]
  simp
  field_simp

theorem OMA.solution : type_of% @OMA.S_mo_376961.main := by
  intro α σ μ hα hσ hμ
  refine ⟨fun u => by simp, fun t => by simp [Real.zero_rpow hα.ne'], fun t u => by
    rw [mul_neg, abs_neg], fun t₁ t₂ u => by rw [← Real.exp_add]; ring_nf,
    fun u => OMA.x217w3_int376961 α σ μ u hα hμ⟩
