import OMAStatements.S_arxiv_2211_04174_c2
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open OMA.S_arxiv_2211_04174_c2 Finset

set_option maxHeartbeats 1200000 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2211_04174_c2.main := by
  intro M G u hu m0 m1 g0 g1 gauss stein
  have hrec (n : ℕ) : H G (n+2) = ((n:ℝ)+1)*(H G n+G (n+1)) := by
    unfold H
    rw [show n+2+3 = n+3+2 by omega, gauss (n+3), show n+2+1 = n+3 by omega]
    push_cast
    ring
  let R := fun k => M k-G k-u*H G k
  have rem (n : ℕ) : |R n| ≤ u^2 * bound G n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      match n with
      | 0 =>
        have gg := gauss 1
        norm_num [g1] at gg
        norm_num [R, bound, H, m0, g0, gg, g1]
      | 1 =>
        have gg := gauss 2
        norm_num at gg
        norm_num [R, bound, H, m1, g1, gg]
      | n+2 =>
        have e : R (n+2) = ((n:ℝ)+1)*(R n+u*R (n+1)+u^2*H G (n+1)) := by
          unfold R
          rw [stein n, gauss n, hrec n]
          ring
        have h : |u*R (n+1)| ≤ u^2*bound G (n+1) := by
          rw [abs_mul]
          exact (mul_le_of_le_one_left (abs_nonneg _) hu).trans (ih _ (by omega))
        have p : 0 ≤ (n:ℝ)+1 := by linarith [Nat.cast_nonneg (α:=ℝ) n]
        rw [e, abs_mul, abs_of_nonneg p, bound, mul_left_comm (u^2)]
        apply mul_le_mul_of_nonneg_left _ p
        have hlast : |u^2*H G (n+1)| = u^2*|H G (n+1)| := by
          rw [abs_mul, abs_of_nonneg (sq_nonneg u)]
        refine (abs_add_le _ _).trans ?_
        rw [hlast]
        linarith [ih n (by omega), abs_add_le (R n) (u*R (n+1))]
  constructor
  · have t := stein 1
    norm_num [m0,m1,stein 0] at t
    linarith
  · intro S a
    rw [mul_sum, ← sum_sub_distrib, ← sum_sub_distrib, mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    apply Finset.sum_le_sum
    intro k _
    rw [show a k*M k-a k*G k-u*(a k*H G k) = a k*R k by unfold R; ring,
      abs_mul, mul_left_comm (u^2)]
    exact mul_le_mul_of_nonneg_left (rem k) (abs_nonneg _)
