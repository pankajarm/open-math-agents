import OMAStatements.S_arxiv_2308_00226_c2
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open OMA.S_arxiv_2308_00226_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2308_00226_c2.main := by
  intro n T ε
  have pair (f g h : PairTest n) :
      (∑ i, ∑ k, ∑ j, T i j k * f i j * g j k * h i k) =
        ∑ i, ∑ k, act T f g i k * h i k := by
    unfold act
    simp_rw [Finset.sum_mul]
  constructor
  · intro cut f g bf bg
    let h : PairTest n := fun i k => if act T f g i k < 0 then -1 else 1
    have bh : bounded h := by
      intro i k
      unfold h
      split <;> simp
    have identify (i k) : act T f g i k * h i k = |act T f g i k| := by
      unfold h
      split
      · next hn => rw [mul_neg_one, abs_of_neg hn]
      · next hn => rw [mul_one, abs_of_nonneg (le_of_not_gt hn)]
    have hcut := cut f g h bf bg bh
    rw [pair] at hcut
    simp_rw [identify] at hcut
    exact (le_abs_self _).trans hcut
  · intro op f g h bf bg bh
    rw [pair]
    apply le_trans _ (op f g bf bg)
    apply le_trans (Finset.abs_sum_le_sum_abs _ _)
    apply Finset.sum_le_sum
    intro i _
    apply le_trans (Finset.abs_sum_le_sum_abs _ _)
    apply Finset.sum_le_sum
    intro k _
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (bh i k) (abs_nonneg _)).trans
      (by rw [mul_one])
