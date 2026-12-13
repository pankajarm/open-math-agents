import OMAStatements.S_mo_119320
import Mathlib
-- Credit: @pankajarm

noncomputable def x218w4E : QuaternionAlgebra ℝ (1 : ℝ) 0 (1 : ℝ) ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ where
  toFun q := !![q.re + q.imI, q.imJ + q.imK; q.imJ - q.imK, q.re - q.imI]
  invFun M := ⟨(M 0 0 + M 1 1) / 2, (M 0 0 - M 1 1) / 2, (M 0 1 + M 1 0) / 2,
    (M 0 1 - M 1 0) / 2⟩
  left_inv q := by
    ext <;> simp
  right_inv M := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring
  map_mul' p q := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  map_add' p q := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring
  commutes' r := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.algebraMap_eq_diagonal]

theorem OMA.solution : type_of% @OMA.S_mo_119320.main := ⟨x218w4E⟩
