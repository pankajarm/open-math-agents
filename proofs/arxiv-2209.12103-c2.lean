import OMAStatements.S_arxiv_2209_12103_c2
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open OMA.S_arxiv_2209_12103_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2209_12103_c2.main := by
  intro V A S T n d t C c p ht hd hp hs ht' complete mix
  have e : edges A S T = (S.card:ℝ)*T.card := by
    unfold edges
    calc
      _ = ∑ x ∈ S, ∑ _y ∈ T, (1:ℝ) := by
        apply Finset.sum_congr rfl
        intro x hx
        exact Finset.sum_congr rfl (complete x hx)
      _ = _ := by simp
  have m := mix S T
  rw [e, hs, ht'] at m
  have fact : ((1-p)^2 * t) * (t*(d*t)^2) ≤ C * (t*(d*t)^2) := by
    convert m using 1 <;> ring
  have u := le_of_mul_le_mul_right fact (mul_pos ht (pow_pos (mul_pos hd ht) 2))
  have w : (1:ℝ)/4 ≤ (1-p)^2 := by nlinarith [sq_nonneg (p-1/2)]
  have b : t ≤ 4*C := by linarith [mul_le_mul_of_nonneg_right w ht.le]
  refine ⟨b, ?_⟩
  intro h
  have h' : c*n^2*t^2 ≤ (t*d^3)*t^2 := by convert h using 1 <;> ring
  exact (le_of_mul_le_mul_right h' (pow_pos ht 2)).trans
    (mul_le_mul_of_nonneg_right b (pow_pos hd 3).le)
