import OMAStatements.S_arxiv_2409_15691_c2
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open OMA.S_arxiv_2409_15691_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2409_15691_c2.main := by
  intro J A D F _ _ _ _ _ _ _ _ w u e mult sep
  have forward (a : D) : ∑ x, period w u x * e a x = exterior w u (e a) := by
    unfold exterior period
    rw [Finset.prod_one_add]
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro S _
    simp [ite_mul, Finset.prod_mul_distrib, map_prod]
  have cancel (y : A) (hy : y ≠ 1) : ∑ a, e a y = 0 := by
    obtain ⟨d, hd⟩ := sep y hy
    have perm : e d y * (∑ a, e a y) = ∑ a, e a y := by
      rw [Finset.mul_sum]
      apply Fintype.sum_equiv (Equiv.mulLeft d)
      intro a
      exact (mult d a y).symm
    by_contra hn
    exact hd (mul_right_cancel₀ hn (perm.trans (one_mul _).symm))
  refine ⟨forward, ?_⟩
  intro x
  simp only [← forward, Finset.sum_mul]
  rw [Finset.sum_comm]
  have inner (y : A) :
      (∑ a, period w u y * e a y * e a x⁻¹) =
      period w u y * (∑ a, e a (y*x⁻¹)) := by
    simp only [Finset.mul_sum, map_mul, mul_assoc]
  simp_rw [inner]
  rw [Finset.sum_eq_single x]
  · simp [mul_comm]
  · intro y _ ne
    have diff : y*x⁻¹ ≠ 1 := by
      intro h
      apply ne
      calc
        y = y*x⁻¹*x := by rw [mul_assoc, inv_mul_cancel, mul_one]
        _ = x := by rw [h, one_mul]
    rw [cancel _ diff, mul_zero]
  · simp
