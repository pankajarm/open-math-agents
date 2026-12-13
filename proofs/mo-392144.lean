import OMAStatements.S_mo_392144
import Mathlib

-- Credit: @pankajarm

open UpperHalfPlane OMA.S_mo_392144

theorem OMA.x202w5_inv (w : ℍ) :
    (matOfUpper w)⁻¹ = !![1 / w.im, -w.re / w.im; 0, 1] := by
  have hb : w.im ≠ 0 := w.im_pos.ne'
  apply Matrix.inv_eq_left_inv
  rw [matOfUpper, Matrix.mul_fin_two]
  ext i j; fin_cases i <;> fin_cases j <;> simp [field]

theorem OMA.x202w5_prod (z w : ℍ) :
    (matOfUpper w)⁻¹ * matOfUpper z = !![z.im / w.im, (z.re - w.re) / w.im; 0, 1] := by
  have hb : w.im ≠ 0 := w.im_pos.ne'
  rw [OMA.x202w5_inv, matOfUpper, Matrix.mul_fin_two]
  ext i j; fin_cases i <;> fin_cases j <;> (simp [field]; try ring)

theorem OMA.solution : type_of% @OMA.S_mo_392144.main := by
  intro z w
  have hb : 0 < w.im := w.im_pos
  have hy : 0 < z.im := z.im_pos
  refine ⟨?_, ?_⟩
  · rw [cosh_dist, Complex.dist_eq]
    field_simp
    ring
  · rw [cosh_dist', OMA.x202w5_prod, Matrix.det_fin_two_of, frobNormSq]
    simp only [Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, mul_one, mul_zero, sub_zero]
    rw [div_eq_div_iff (by positivity) (by positivity)]
    field_simp
    ring
