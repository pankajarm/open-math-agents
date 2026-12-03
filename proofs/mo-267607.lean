import OMAStatements.S_mo_267607
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_267607.main := by
  intro lam
  unfold OMA.S_mo_267607.V
  refine ⟨⟨fun h => ?_, fun h x y => ?_⟩, fun h M => ?_⟩
  · by_contra hl
    push Not at hl
    have := h 1 1
    nlinarith
  · have h1 : 0 ≤ x^2*y^2 := by positivity
    nlinarith [sq_nonneg (x^2-y^2)]
  · set s : ℝ := |M| / (lam - 2) + 1 with hs
    have hl : 0 < lam - 2 := by linarith
    have hs1 : 1 ≤ s := by
      have : 0 ≤ |M| / (lam - 2) := div_nonneg (abs_nonneg _) hl.le
      linarith
    have hs2 : (lam - 2) * s = |M| + (lam - 2) := by
      rw [hs, mul_add, mul_div_cancel₀ _ hl.ne', mul_one]
    refine ⟨s, s, ?_⟩
    have h4 : s ≤ s^4 := by
      have : 1 ≤ s^3 := one_le_pow₀ hs1
      nlinarith
    have hM := neg_abs_le M
    have h5 : (lam - 2) * s ≤ (lam - 2) * s^4 := mul_le_mul_of_nonneg_left h4 hl.le
    have h6 : s^4 + s^4 - lam * s^2 * s^2 = -((lam - 2) * s^4) := by ring
    rw [h6]
    linarith
