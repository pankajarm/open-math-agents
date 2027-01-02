import OMAStatements.S_arxiv_2008_09460_c2
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open OMA.S_arxiv_2008_09460_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2008_09460_c2.main := by
  intro n m h hm hmn hh hn x
  have cal : ∀ k : ℕ, 2 * total k = (k:ℝ)^2 + k := by
    intro k
    induction k with
    | zero => simp [total]
    | succ k ih =>
      unfold total at *
      rw [Finset.sum_range_succ, Nat.cast_succ]
      linarith
  have eq : 2 * loss n m h = 1 - x^2 + h * (1-x) := by
    calc
      2 * loss n m h = h^2 * (2 * total n - 2 * total m) := by unfold loss; ring
      _ = ((n:ℝ)*h)^2 - x^2 + h * (n*h-x) := by rw [cal, cal]; unfold x; ring
      _ = _ := by rw [hn]; ring
  have h0 : 0 ≤ x := mul_nonneg (Nat.cast_nonneg _) hh.le
  have h1 : x ≤ 1 := hn ▸ (show x ≤ (n:ℝ) * h from
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hmn) hh.le)
  refine ⟨eq, ?_, ?_⟩
  · linarith [mul_nonneg hh.le (sub_nonneg.mpr h1)]
  · linarith [mul_nonneg hh.le h0]
