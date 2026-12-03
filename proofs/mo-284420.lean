import OMAStatements.S_mo_284420
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_284420.main := by
  intro a b c x₁ x₂ ha hc hb
  refine ⟨fun y => ?_, ?_⟩
  · have hc' : c ≠ 0 := hc.ne'
    have key : a*x₁^2+2*b*x₁*y+c*y^2 - (a*x₁^2+2*b*x₁*(-b*x₁/c)+c*(-b*x₁/c)^2)
        = (c*y + b*x₁)^2 / c := by
      field_simp
      ring
    have : 0 ≤ (c*y + b*x₁)^2 / c := div_nonneg (sq_nonneg _) hc.le
    linarith
  · rw [← abs_mul]
    have hc' : c ≠ 0 := hc.ne'
    have : -b*x₂/c - (-b*x₁/c) = -(b/c*(x₂-x₁)) := by
      field_simp
      ring
    rw [this, abs_neg]
