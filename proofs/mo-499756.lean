import OMAStatements.S_mo_499756
import Mathlib
-- Credit: @pankajarm

open scoped TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_499756.main := by
  intro A B K L E _ _ _ _ _ _ _ _ _ _ _ _ _
  refine ⟨TensorProduct.AlgebraTensorModule.cancelBaseChange A B L L E ≪≫ₗ
    (TensorProduct.AlgebraTensorModule.cancelBaseChange A K L L E).symm, ?_⟩
  intro l b x
  simp only [LinearEquiv.trans_apply,
    TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul,
    TensorProduct.AlgebraTensorModule.cancelBaseChange_symm_tmul]
  rw [Algebra.smul_def, mul_comm]
