import OMAStatements.S_arxiv_2503_19734_c2
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

open OMA.S_arxiv_2503_19734_c2

open Finset

private theorem telescope (n N : Nat) (hn : n ≤ N) (f : Nat → ℝ) :
    (∑ k ∈ range N, above k n * (f (k+1) - f k)) = f n - f 0 := by
  rw [← sum_range_sub f n]
  calc
    _ = ∑ k ∈ range n, above k n * (f (k+1) - f k) := by
        symm
        apply sum_subset (range_mono hn)
        intro k _ h
        simp [above,show ¬ k < n from fun lt => h (mem_range.mpr lt)]
    _ = _ := by
        apply sum_congr rfl
        intro k hk
        simp [above,mem_range.mp hk]

theorem OMA.solution : type_of% @OMA.S_arxiv_2503_19734_c2.main := by
  intro I _ a b N ha hb
  constructor
  · intro f
    simp only [shift, sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    simp only [sub_mul, sum_sub_distrib, telescope _ _ (ha i) f, telescope _ _ (hb i) f]
    ring
  · intro ξ rule k hk
    have e := rule (above k)
    rw [sum_eq_single_of_mem k (mem_range.mpr hk)] at e
    · simp only [above, Nat.lt_succ_self, if_true, lt_self_iff_false, if_false,
        sub_zero, mul_one] at e
      exact e.symm
    · intro i _ ne
      by_cases hi : k < i
      · simp [above, hi, show k < i+1 by omega]
      · simp [above, hi, show ¬ k < i+1 by omega]
