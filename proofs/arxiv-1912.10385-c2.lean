import OMAStatements.S_arxiv_1912_10385_c2
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

open OMA.S_arxiv_1912_10385_c2

open Finset

private theorem diagonal (k : Nat) : ct (4*k) =
    (4*k).choose k * (3*k).choose k * (2*k).choose k * (2*k).choose k := by
  unfold ct
  rw [sum_eq_single_of_mem k (mem_range.mpr (by omega))]
  · rw [sum_eq_single_of_mem k (mem_range.mpr (by omega))]
    · rw [sum_eq_single_of_mem k (mem_range.mpr (by omega))]
      · simp only [term, show 2*k-k = k by omega, show 3*k-k = 2*k by omega,
          show 4*k-k = 3*k by omega, and_self, if_true]
      · intro c hc ne
        simp only [mem_range] at hc
        simp only [term]
        rw [if_neg (by omega)]
    · intro b hb ne
      apply sum_eq_zero
      intro c hc
      simp only [mem_range] at hb hc
      simp only [term]
      rw [if_neg (by omega)]
  · intro a ha ne
    apply sum_eq_zero
    intro b hb
    apply sum_eq_zero
    intro c hc
    simp only [mem_range] at ha hb hc
    simp only [term]
    rw [if_neg (by omega)]

theorem OMA.solution : type_of% @OMA.S_arxiv_1912_10385_c2.main := by
  constructor
  · intro d hd
    apply sum_eq_zero
    intro a ha
    apply sum_eq_zero
    intro b hb
    apply sum_eq_zero
    intro c hc
    simp only [mem_range] at ha hb hc
    simp only [term]
    rw [if_neg (by omega)]
  · intro k
    have h (n m : Nat) (hn : n = k+m) :
        n.choose k * k.factorial * m.factorial = n.factorial := by
      subst n
      simpa using Nat.choose_mul_factorial_mul_factorial (show k ≤ k+m by omega)
    rw [diagonal]
    calc
      _ = ((4*k).choose k*k.factorial) * ((3*k).choose k*k.factorial) *
        ((2*k).choose k*k.factorial*k.factorial) *
        ((2*k).choose k*k.factorial*k.factorial) := by ring
      _ = _ := by
        rw [h (2*k) k (by omega),mul_assoc ((4*k).choose k*k.factorial),
          h (3*k) (2*k) (by omega),h (4*k) (3*k) (by omega)]
