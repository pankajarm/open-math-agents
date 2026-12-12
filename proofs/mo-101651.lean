import OMAStatements.S_mo_101651
import Mathlib
-- Credit: @pankajarm

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_101651.main := by
  intro n M b i A c hA
  constructor
  · rintro ⟨x, hx, hpos⟩ j
    have hu : IsUnit A.det := isUnit_iff_ne_zero.mpr hA
    have canc : ∀ v w, A *ᵥ v = A *ᵥ w → v = w := by
      intro v w hvw
      have := congrArg (fun u => A⁻¹ *ᵥ u) hvw
      simpa [mulVec_mulVec, nonsing_inv_mul _ hu] using this
    have key : A.det • x = cramer A c := by
      apply canc
      rw [mulVec_smul, hx, mulVec_cramer]
    have hj := congrFun key j
    rw [cramer_apply, Pi.smul_apply, smul_eq_mul] at hj
    rw [← hj, ← mul_assoc]
    exact mul_nonneg (mul_self_nonneg _) (hpos j)
  · intro h
    refine ⟨A.det⁻¹ • cramer A c, ?_, ?_⟩
    · rw [mulVec_smul, mulVec_cramer, smul_smul, inv_mul_cancel₀ hA, one_smul]
    · intro j
      rw [Pi.smul_apply, cramer_apply, smul_eq_mul]
      have := h j
      have h2 : A.det⁻¹ * (A.updateCol j c).det = (A.det * (A.updateCol j c).det) / (A.det * A.det) := by
        field_simp
      rw [h2]
      exact div_nonneg this (mul_self_nonneg _)
