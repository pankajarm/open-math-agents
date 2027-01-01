import OMAStatements.S_mo_53109_c2
import Mathlib

namespace W4P53109

open Polynomial

lemma four_cubes : ∃ a : Fin 4 → ℚ[X], (X : ℚ[X]) = ∑ i, a i ^ 3 := by
  set k : ℚ[X] := C (1 / 6 : ℚ) with hk
  have h : k * 6 = 1 := by
    rw [hk, show (6 : ℚ[X]) = C 6 from (map_ofNat C 6).symm, ← C_mul]
    norm_num
  refine ⟨![k * X + 1, -(k * X), -(k * X), k * X - 1], ?_⟩
  rw [Fin.sum_univ_four]
  change (X : ℚ[X]) = (k * X + 1) ^ 3 + (-(k * X)) ^ 3 + (-(k * X)) ^ 3 + (k * X - 1) ^ 3
  linear_combination (-(X : ℚ[X])) * h

lemma no_cubes (m : ℕ) (a : Fin m → ℤ[X]) : (X : ℤ[X]) ≠ ∑ i, a i ^ 3 := by
  intro h
  have hd := congrArg (fun p => (derivative p).coeff 0) h
  simp only [derivative_X, derivative_sum, derivative_pow] at hd
  have h3 : ∑ i, C ((3 : ℕ) : ℤ) * a i ^ (3 - 1) * derivative (a i) =
      C (3 : ℤ) * ∑ i, a i ^ 2 * derivative (a i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    norm_num
    ring
  rw [h3, coeff_C_mul, coeff_one_zero] at hd
  omega

end W4P53109

theorem OMA.solution : type_of% @OMA.S_mo_53109_c2.main :=
  ⟨W4P53109.four_cubes, W4P53109.no_cubes⟩
