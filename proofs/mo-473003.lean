import OMAStatements.S_mo_473003
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_473003 in
theorem OMA.solution : type_of% @OMA.S_mo_473003.main := by
  refine ⟨fun t => ⟨?_, ?_, ?_⟩, fun s t => ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · simp [matA, Matrix.det_fin_two, ← Real.exp_add]
  · simp [matB, Matrix.det_fin_two, ← sq, Real.cosh_sq_sub_sinh_sq]
  · simp [matK, Matrix.det_fin_two, ← sq, Real.cos_sq_add_sin_sq]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [matA, Matrix.mul_apply, Fin.sum_univ_two, Real.exp_add, neg_add] <;> ring
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [matB, Matrix.mul_apply, Fin.sum_univ_two, Real.cosh_add, Real.sinh_add] <;> ring
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [matK, Matrix.mul_apply, Fin.sum_univ_two, Real.cos_add, Real.sin_add] <;> ring
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [genA, genB, genK, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [genA, genB, genK, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [genA, genB, genK, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
