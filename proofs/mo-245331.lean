import OMAStatements.S_mo_245331
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_245331.main := by
  intro h
  have ha : (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ) * star !![0, 1; 0, 0] = !![1, 0; 0, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply]
  have hinv : ((!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ) + 1)⁻¹ = !![1/2, 0; 0, 1] := by
    apply Matrix.inv_eq_left_inv
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
    all_goals norm_num
  have hu : IsUnit ((!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ) * star !![0, 1; 0, 0] + 1) := by
    rw [ha, Matrix.isUnit_iff_isUnit_det]; simp [Matrix.det_fin_two]
    try norm_num
  have := congrFun (congrFun (h _ hu) (Sum.inl 0)) (Sum.inl 0)
  have hs : star (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ) = !![0, 0; 1, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.star_apply]
  rw [ha, hinv, hs] at this
  simp [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, Matrix.fromBlocks] at this

