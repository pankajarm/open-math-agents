import OMAStatements.S_arxiv_2401_10507_c2
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open OMA.S_arxiv_2401_10507_c2

open Finset

theorem OMA.solution : type_of% @OMA.S_arxiv_2401_10507_c2.main := by
  intro I Ω fi E Y X _centered decomp
  have expand (n : ℕ) : discrepancy (E n) (Y n) =
      E n (X n ^ 4) - 3 * E n (X n ^ 2)^2 := by
    rw [show X n ^ 4 = X n ^ 2 * X n ^ 2 by ring, decomp, map_sum, sq]
    unfold discrepancy
    rw [Finset.sum_mul, map_sum, Finset.sum_mul, mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    rw [mul_sum, map_sum, mul_sum, mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    ring
  refine ⟨expand, ?_⟩
  intro m v δ hp approx
  have pos : 0 < 1+6*|m| := by linarith [abs_nonneg m]
  let ε := δ/(1+6*|m|)
  have ep : 0 < ε := div_pos hp pos
  have he : ε*(1+6*|m|) = δ := div_mul_cancel₀ _ pos.ne'
  obtain ⟨n,h2,h4,hd⟩ := approx ε ep
  rw [expand] at hd
  have hmul : |m*(E n (X n ^ 2)-m)| ≤ |m| * ε := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left h2.le (abs_nonneg _)
  have low := (abs_le.mp hmul).1
  have high := (abs_lt.mp h4).2
  linarith only [hd, low, high, he, sq_nonneg (E n (X n ^ 2)-m)]
