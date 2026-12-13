import OMAStatements.S_mo_452599
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_452599.main := by
  intro n U V
  have h1 : ((V * U * V⁻¹ : Matrix.unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) = (V : Matrix (Fin n) (Fin n) ℂ) * U * star (V : Matrix (Fin n) (Fin n) ℂ) := by
    simp
  have h2 : ((U⁻¹ : Matrix.unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) = star (U : Matrix (Fin n) (Fin n) ℂ) := by simp
  refine ⟨?_, ?_, ?_⟩
  · rw [h1, Matrix.trace_mul_cycle]
    rw [show star (V : Matrix (Fin n) (Fin n) ℂ) * V = 1 from Unitary.star_mul_self_of_mem V.2, Matrix.one_mul]
  · rw [h2, Matrix.star_eq_conjTranspose, Matrix.trace_conjTranspose]
  · unfold Matrix.trace Matrix.diag
    calc ‖∑ i, (U : Matrix (Fin n) (Fin n) ℂ) i i‖ ≤ ∑ i, ‖(U : Matrix (Fin n) (Fin n) ℂ) i i‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ => entry_norm_bound_of_unitary U.2 i i
      _ = n := by simp
