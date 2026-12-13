import OMAStatements.S_mo_468311
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_468311.main := by
  intro k G _ _ H _ χ a ρ
  simp only [ρ, Finset.mul_sum, Finset.sum_mul]
  refine Fintype.sum_equiv (Equiv.mulLeft a) _ _ (fun h => ?_)
  simp only [Equiv.coe_mulLeft, Subgroup.coe_mul]
  rw [mul_assoc _ (MonoidAlgebra.single _ _) (MonoidAlgebra.single _ _),
    MonoidAlgebra.single_mul_single, ← mul_assoc, ← mul_assoc, MonoidAlgebra.single_mul_single]
  simp [mul_assoc]
