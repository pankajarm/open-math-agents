import OMAStatements.S_mo_488028
import Mathlib

namespace OMA.W219c

open Polynomial

lemma cub (a1 b1 a2 b2 a3 b3 : ℂ) :
    (C a1 * X - C b1) * (C a2 * X - C b2) * (C a3 * X - C b3) =
      C (a1 * a2 * a3) * X ^ 3 - C (a1 * a2 * b3 + a1 * b2 * a3 + b1 * a2 * a3) * X ^ 2
      + C (a1 * b2 * b3 + b1 * a2 * b3 + b1 * b2 * a3) * X - C (b1 * b2 * b3) := by
  simp only [map_mul, map_add]
  ring

lemma cub0 (a1 b1 a2 b2 a3 b3 : ℂ) :
    ((C a1 * X - C b1) * (C a2 * X - C b2) * (C a3 * X - C b3)).coeff 0 = -(b1 * b2 * b3) := by
  rw [cub]; simp only [coeff_sub, coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]; norm_num

lemma cub1 (a1 b1 a2 b2 a3 b3 : ℂ) :
    ((C a1 * X - C b1) * (C a2 * X - C b2) * (C a3 * X - C b3)).coeff 1 =
      a1 * b2 * b3 + b1 * a2 * b3 + b1 * b2 * a3 := by
  rw [cub]; simp only [coeff_sub, coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]; norm_num

lemma cub2 (a1 b1 a2 b2 a3 b3 : ℂ) :
    ((C a1 * X - C b1) * (C a2 * X - C b2) * (C a3 * X - C b3)).coeff 2 =
      -(a1 * a2 * b3 + a1 * b2 * a3 + b1 * a2 * a3) := by
  rw [cub]; simp only [coeff_sub, coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]; norm_num

lemma cub3 (a1 b1 a2 b2 a3 b3 : ℂ) :
    ((C a1 * X - C b1) * (C a2 * X - C b2) * (C a3 * X - C b3)).coeff 3 = a1 * a2 * a3 := by
  rw [cub]; simp only [coeff_sub, coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]; norm_num

lemma det4 (M : Matrix (Fin 4) (Fin 4) ℂ) : M.det =
    M 0 0 * (M 1 1 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) - M 1 2 * (M 2 1 * M 3 3 - M 2 3 * M 3 1)
      + M 1 3 * (M 2 1 * M 3 2 - M 2 2 * M 3 1))
    - M 0 1 * (M 1 0 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) - M 1 2 * (M 2 0 * M 3 3 - M 2 3 * M 3 0)
      + M 1 3 * (M 2 0 * M 3 2 - M 2 2 * M 3 0))
    + M 0 2 * (M 1 0 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) - M 1 1 * (M 2 0 * M 3 3 - M 2 3 * M 3 0)
      + M 1 3 * (M 2 0 * M 3 1 - M 2 1 * M 3 0))
    - M 0 3 * (M 1 0 * (M 2 1 * M 3 2 - M 2 2 * M 3 1) - M 1 1 * (M 2 0 * M 3 2 - M 2 2 * M 3 0)
      + M 1 2 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) := by
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, Fin.succAbove, Matrix.submatrix]
  ring


open OMA.S_mo_488028 in
lemma detA (u v : Fin 4 → Fin 4 → ℂ) : (A u v).det =
    (Matrix.of ![![-(v 0 1 * v 0 2 * v 0 3), -(v 1 0 * v 1 2 * v 1 3), -(v 2 0 * v 2 1 * v 2 3), -(v 3 0 * v 3 1 * v 3 2)],
      ![u 0 1 * v 0 2 * v 0 3 + v 0 1 * u 0 2 * v 0 3 + v 0 1 * v 0 2 * u 0 3,
        u 1 0 * v 1 2 * v 1 3 + v 1 0 * u 1 2 * v 1 3 + v 1 0 * v 1 2 * u 1 3,
        u 2 0 * v 2 1 * v 2 3 + v 2 0 * u 2 1 * v 2 3 + v 2 0 * v 2 1 * u 2 3,
        u 3 0 * v 3 1 * v 3 2 + v 3 0 * u 3 1 * v 3 2 + v 3 0 * v 3 1 * u 3 2],
      ![-(u 0 1 * u 0 2 * v 0 3 + u 0 1 * v 0 2 * u 0 3 + v 0 1 * u 0 2 * u 0 3),
        -(u 1 0 * u 1 2 * v 1 3 + u 1 0 * v 1 2 * u 1 3 + v 1 0 * u 1 2 * u 1 3),
        -(u 2 0 * u 2 1 * v 2 3 + u 2 0 * v 2 1 * u 2 3 + v 2 0 * u 2 1 * u 2 3),
        -(u 3 0 * u 3 1 * v 3 2 + u 3 0 * v 3 1 * u 3 2 + v 3 0 * u 3 1 * u 3 2)],
      ![u 0 1 * u 0 2 * u 0 3, u 1 0 * u 1 2 * u 1 3, u 2 0 * u 2 1 * u 2 3, u 3 0 * u 3 1 * u 3 2]]).det := by
  congr 1
  ext k j
  fin_cases k <;> fin_cases j <;>
    simp [A, pp, lin, Fin.prod_univ_four, cub0, cub1, cub2, cub3] <;> ring


open OMA.S_mo_488028 in
lemma detAt (u v : Fin 4 → Fin 4 → ℂ) : (At u v).det =
    (Matrix.of ![![-(v 1 0 * v 2 0 * v 3 0),
        -(v 0 1 * v 2 1 * v 3 1),
        -(v 0 2 * v 1 2 * v 3 2),
        -(v 0 3 * v 1 3 * v 2 3)],
      ![u 1 0 * v 2 0 * v 3 0 + v 1 0 * u 2 0 * v 3 0 + v 1 0 * v 2 0 * u 3 0,
        u 0 1 * v 2 1 * v 3 1 + v 0 1 * u 2 1 * v 3 1 + v 0 1 * v 2 1 * u 3 1,
        u 0 2 * v 1 2 * v 3 2 + v 0 2 * u 1 2 * v 3 2 + v 0 2 * v 1 2 * u 3 2,
        u 0 3 * v 1 3 * v 2 3 + v 0 3 * u 1 3 * v 2 3 + v 0 3 * v 1 3 * u 2 3],
      ![-(u 1 0 * u 2 0 * v 3 0 + u 1 0 * v 2 0 * u 3 0 + v 1 0 * u 2 0 * u 3 0),
        -(u 0 1 * u 2 1 * v 3 1 + u 0 1 * v 2 1 * u 3 1 + v 0 1 * u 2 1 * u 3 1),
        -(u 0 2 * u 1 2 * v 3 2 + u 0 2 * v 1 2 * u 3 2 + v 0 2 * u 1 2 * u 3 2),
        -(u 0 3 * u 1 3 * v 2 3 + u 0 3 * v 1 3 * u 2 3 + v 0 3 * u 1 3 * u 2 3)],
      ![u 1 0 * u 2 0 * u 3 0,
        u 0 1 * u 2 1 * u 3 1,
        u 0 2 * u 1 2 * u 3 2,
        u 0 3 * u 1 3 * u 2 3]]).det := by
  congr 1
  ext k j
  fin_cases k <;> fin_cases j <;>
    simp [At, pt, lin, Fin.prod_univ_four, cub1, cub2, cub3]

open OMA.S_mo_488028 in
lemma beta_eq (u v : Fin 4 → Fin 4 → ℂ) : beta u v =
    dt u v 0 1 1 0 * dt u v 0 2 2 0 * dt u v 0 3 3 0 * dt u v 1 2 2 1 * dt u v 1 3 3 1 *
      dt u v 2 3 3 2 := by
  simp only [beta, Fin.prod_univ_four, Fin.reduceLT, ite_true, ite_false, one_mul, mul_one]
  ring

open OMA.S_mo_488028 in
lemma betat_eq (u v : Fin 4 → Fin 4 → ℂ) : betat u v =
    dt u v 1 0 0 1 * dt u v 2 0 0 2 * dt u v 3 0 0 3 * dt u v 2 1 1 2 * dt u v 3 1 1 3 *
      dt u v 3 2 2 3 := by
  simp only [betat, Fin.prod_univ_four, Fin.reduceLT, ite_true, ite_false, one_mul, mul_one]
  ring

open OMA.S_mo_488028 in
lemma flip_inv (u v : Fin 4 → Fin 4 → ℂ) (i j : Fin 4) :
    (dt u v j i i j)⁻¹ = -(dt u v i j j i)⁻¹ := by
  rw [← inv_neg]
  congr 1
  unfold dt
  ring

end OMA.W219c

open OMA.S_mo_488028 in
set_option maxHeartbeats 4000000 in
open OMA.S_mo_488028 in
theorem OMA.solution : type_of% @OMA.S_mo_488028.main := by
  intro u v _
  unfold D Dt
  rw [OMA.W219c.detA, OMA.W219c.detAt, OMA.W219c.det4, OMA.W219c.det4, OMA.W219c.beta_eq,
    OMA.W219c.betat_eq]
  simp only [Matrix.of_apply, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
  unfold Cr
  simp only [div_eq_mul_inv, mul_inv]
  rw [OMA.W219c.flip_inv u v 0 1, OMA.W219c.flip_inv u v 0 2, OMA.W219c.flip_inv u v 0 3,
    OMA.W219c.flip_inv u v 1 2, OMA.W219c.flip_inv u v 1 3, OMA.W219c.flip_inv u v 2 3]
  generalize (dt u v 0 1 1 0)⁻¹ = w01
  generalize (dt u v 0 2 2 0)⁻¹ = w02
  generalize (dt u v 0 3 3 0)⁻¹ = w03
  generalize (dt u v 1 2 2 1)⁻¹ = w12
  generalize (dt u v 1 3 3 1)⁻¹ = w13
  generalize (dt u v 2 3 3 2)⁻¹ = w23
  unfold dt
  ring
