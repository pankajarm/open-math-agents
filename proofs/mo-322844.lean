import OMAStatements.S_mo_322844
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_322844.main := by
  intro H _ Γ _ f
  refine ⟨?_, ?_⟩
  · intro γ₁ γ₂ x y
    unfold OMA.S_mo_322844.automorphicKernel
    refine Fintype.sum_equiv ((Equiv.mulLeft γ₁⁻¹).trans (Equiv.mulRight γ₂)) _ _ (fun γ => ?_)
    simp only [Equiv.trans_apply, Equiv.coe_mulLeft, Equiv.coe_mulRight, Subgroup.coe_mul,
      Subgroup.coe_inv, mul_inv_rev, mul_assoc]
  · intro hf x y
    unfold OMA.S_mo_322844.automorphicKernel
    rw [star_sum]
    refine Fintype.sum_equiv (Equiv.inv Γ) _ _ (fun γ => ?_)
    rw [← hf]
    simp only [Equiv.inv_apply, Subgroup.coe_inv, mul_inv_rev, inv_inv, mul_assoc]
