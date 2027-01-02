import OMAStatements.S_arxiv_2104_05697_c2
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open OMA.S_arxiv_2104_05697_c2

open Finset

private theorem singleFactor (x : ℝ) (n : ℕ) :
    (∑ b : Bool, signB b * (signB b * x)^n) =
      if n % 2 = 1 then 2*x^n else 0 := by
  rw [Fintype.sum_bool]
  by_cases h : n % 2 = 1
  · rw [if_pos h]
    have hn : n = 2 * (n/2) + 1 := by omega
    simp only [signB, Bool.false_eq_true, if_false, if_true, mul_pow, one_pow, one_mul]
    rw [show (-1:ℝ)^n = -1 by rw [hn, pow_succ, pow_mul]; norm_num]
    ring
  · rw [if_neg h]
    have hn : n = 2 * (n/2) := by omega
    simp only [signB, Bool.false_eq_true, if_false, if_true, mul_pow, one_pow, one_mul]
    rw [show (-1:ℝ)^n = 1 by rw [hn, pow_mul]; norm_num]
    ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2104_05697_c2.main := by
  constructor
  · intro I A fi di S m c x
    unfold series
    simp only [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro a _
    let f (i : I) (b : Bool) := signB b * (signB b*x i)^(m a i)
    have split (b : I → Bool) :
        (∏ i, signB (b i)) * (c a * ∏ i, (signB (b i)*x i)^(m a i)) =
          c a * ∏ i, f i (b i) := by
      unfold f
      rw [prod_mul_distrib]
      ring
    simp only [split, ← mul_sum, ← Fintype.prod_sum f]
    have factor (i : I) : (∑ b, f i b) =
        if m a i % 2 = 1 then 2*x i^(m a i) else 0 := singleFactor _ _
    simp only [factor]
    by_cases h : ∀ i, m a i % 2 = 1
    · simp [h, prod_mul_distrib]
      <;> ring
    · rw [if_neg h]
      obtain ⟨i,hi⟩ := not_forall.mp h
      rw [prod_eq_zero (mem_univ i) (by rw [if_neg hi]), mul_zero, mul_zero]
  · intro z w hm hp
    rw [sq_sub_sq]
    field_simp
    ring
