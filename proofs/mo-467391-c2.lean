import OMAStatements.S_mo_467391_c2
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open OMA.S_mo_467391_c2

theorem OMA.solution : type_of% @OMA.S_mo_467391_c2.main := by
  intro f u a K bd lip mass recov x y r hr hxy
  have each (j : Nat) : |u j x - u j y| ≤ 2*(2^j*a j)*r := by
    have ha := (abs_nonneg _).trans (bd j x)
    have hp : (0 : ℝ) ≤ 2^j := pow_nonneg (by norm_num) j
    by_cases h : 1 ≤ 2^j*r
    · have h1 := abs_sub (u j x) (u j y)
      nlinarith [bd j x,bd j y,mul_le_mul_of_nonneg_left h ha]
    · have h0 := mul_nonneg hp hr
      have h1 := mul_le_mul_of_nonneg_left hxy (mul_nonneg (sq_nonneg ((2:ℝ)^j)) ha)
      have h2 := mul_le_mul_of_nonneg_left (le_of_not_ge h) (mul_nonneg ha h0)
      nlinarith [lip j x y, mul_nonneg ha h0]
  have partials (n : Nat) :
      |∑ j ∈ Finset.range n, (u j x - u j y)| ≤
       2*(∑ j ∈ Finset.range n, 2^j*a j)*r := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ,Finset.sum_range_succ]
      exact (abs_add_le _ _).trans (by linarith [each n])
  by_contra! gt
  obtain ⟨n,h⟩ := recov x y (|f x-f y|-2*K*r) (by linarith)
  let s := ∑ j ∈ Finset.range n, (u j x-u j y)
  have b : |s| ≤ 2*K*r :=
    (partials n).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mass n) (by norm_num)) hr)
  have t := abs_add_le (f x-f y-s) s
  rw [sub_add_cancel] at t
  change |f x-f y-s| < _ at h
  linarith
