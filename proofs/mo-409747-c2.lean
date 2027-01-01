import OMAStatements.S_mo_409747_c2
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

open OMA.S_mo_409747_c2

theorem OMA.solution : type_of% @OMA.S_mo_409747_c2.main := by
  intro K _ o J3 J6 J7 J8 ho hthree
  rw [Fintype.linearIndependent_iff]
  intro a ha
  simp only [Fin.sum_univ_succ] at ha
  have h6 := congrFun ha 6
  have h7 := congrFun ha 7
  simp [columns] at h6 h7
  have ht : a 6 = 0 := by
    have hz : a 6 * o⁻¹ = 0 := by linear_combination h6 - h7
    exact (mul_eq_zero.mp hz).resolve_right (inv_ne_zero ho)
  have h0 := congrFun ha 0
  have h1 := congrFun ha 1
  have h2 := congrFun ha 2
  have h3 := congrFun ha 3
  have h4 := congrFun ha 4
  have h5 := congrFun ha 5
  simp [columns, ht] at h0 h1 h2 h3 h4 h5
  have eliminate (b : K) (h : a 0 + b * o⁻¹ = 0) : b = -(a 0 * o) := by
    apply mul_right_cancel₀ (inv_ne_zero ho)
    rw [neg_mul, mul_inv_cancel_right₀ ho]
    exact eq_neg_of_add_eq_zero_right h
  have b1 := eliminate _ h1
  have b2 := eliminate _ h2
  have b3 := eliminate _ h3
  rw [b1, b2, b3] at h0
  have az : a 0 = 0 := by
    have hz : a 0 * o * (o - 3) = 0 := by
      calc
        _ = a 0 * o ^ 2 + (-(a 0 * o) + (-(a 0 * o) + -(a 0 * o))) := by ring
        _ = 0 := h0
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr hthree))).resolve_right ho
  simp [az] at b1 b2 b3
  have b4 := h4.resolve_right ho
  have b5 := h5.resolve_right ho
  intro i
  fin_cases i <;> simp [az, b1, b2, b3, b4, b5, ht]
