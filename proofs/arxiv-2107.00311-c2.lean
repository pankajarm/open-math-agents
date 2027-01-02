import OMAStatements.S_arxiv_2107_00311_c2
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open OMA.S_arxiv_2107_00311_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2107_00311_c2.main := by
  intro I _ n a m κ hk hm spec support
  have contraction (i : I) : m i ≤ 1 := by
    have sq : (m i)^2 < 1 := by
      apply lt_of_mul_lt_mul_right _ (add_nonneg (sq_nonneg (n i : ℝ)) hk.le)
      rw [spec i, one_mul]
      linarith
    nlinarith [sq_nonneg (m i - 1)]
  have pair (i j : I) : m i*m j ≤ 1 :=
    (mul_le_mul_of_nonneg_right (contraction i) (hm j)).trans
      (by simpa using contraction j)
  unfold fourth
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => ?_
  by_cases h : n i+n j = n k+n l
  · rw [if_pos h, if_pos h]
    have pos : 0 ≤ a i*a j*a k*a l := by
      rcases support with ha|sidon
      · exact mul_nonneg (mul_nonneg (mul_nonneg (ha i) (ha j)) (ha k)) (ha l)
      · rcases sidon i j k l h with ⟨hk,hl⟩|⟨hl,hk⟩ <;>
          (rw [←hk, ←hl]; nlinarith [sq_nonneg (a i*a j)])
    have coeff : (m i*m j)*(m k*m l) ≤ 1 :=
      (mul_le_mul_of_nonneg_right (pair i j) (mul_nonneg (hm k) (hm l))).trans
        (by simpa using pair k l)
    calc
      _ = (m i*m j)*(m k*m l)*(a i*a j*a k*a l) := by ring
      _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right coeff pos
  · simp [h]
