import OMAStatements.S_mo_420930
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_420930.main := by
  intro k A B _ _ _ _ _ W star oneB
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x y z
    simp only [star, LinearEquiv.symm_apply_apply, mul_assoc]
  · intro x
    simp only [star, oneB, LinearEquiv.symm_apply_apply, one_mul, mul_one,
      LinearEquiv.apply_symm_apply]
    exact ⟨trivial, trivial⟩
  · intro x y z
    simp only [star, map_add, mul_add, add_mul]
    exact ⟨trivial, trivial⟩
  · intro c x y
    simp only [star, map_smul, smul_mul_assoc, mul_smul_comm]
    exact ⟨trivial, trivial⟩
  · intro a b
    simp only [star, LinearEquiv.symm_apply_apply]
