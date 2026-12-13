import OMAStatements.S_mo_289321
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_289321.main := by
  intro R _ a_F α₁ α₂
  refine ⟨?_, ?_, ?_⟩
  · simp only [OMA.S_mo_289321.normFormDisc, OMA.S_mo_289321.coeffMatrix, Matrix.det_fin_two_of]
    ring
  · simp only [OMA.S_mo_289321.normFormDisc, OMA.S_mo_289321.coeffMatrix, Matrix.det_fin_two_of]
    ring
  · intro g hg
    rw [Matrix.det_mul, hg, mul_one]
    rfl
