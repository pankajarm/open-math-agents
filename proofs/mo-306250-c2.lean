import OMAStatements.S_mo_306250_c2
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Fintype.Basic

open OMA.S_mo_306250_c2

theorem OMA.solution : type_of% @OMA.S_mo_306250_c2.main := by
  classical
  intro I W K F _ _ _ _ _ w u v D q _ hd hn
  have group (e : W → F) :
      (∑ a, e a * coeff w u v a) = ∑ i, e (w i) * (u i * v i) := by
    unfold coeff
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    simp [mul_ite]
  refine ⟨?_,?_,?_⟩
  · intro e
    rw [group, Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.mul_sum,mul_left_comm,hd]
  · simpa using (group (fun _ => 1)).trans (by simpa using hn)
  · intro a h
    by_contra no
    apply h
    apply Finset.sum_eq_zero
    intro i _
    exact if_neg (fun e => no ⟨i,e⟩)
