import OMAStatements.S_mo_313906
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_313906.main := by
  intro A _ _ _ _ x y
  refine ⟨fun hx hy => ?_, ?_, ?_⟩
  · unfold OMA.S_mo_313906.jmul
    rw [IsSelfAdjoint, star_smul, star_add, star_mul, star_mul, hx.star_eq, hy.star_eq,
      add_comm, star_trivial]
  · unfold OMA.S_mo_313906.jmul
    rw [add_comm]
  · unfold OMA.S_mo_313906.jmul
    simp only [smul_add, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, smul_smul,
      mul_assoc]
    abel
