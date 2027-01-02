import OMAStatements.S_mo_307504_c2
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open OMA.S_mo_307504_c2 Finset

theorem OMA.solution : type_of% @OMA.S_mo_307504_c2.main := by
  intro I K _ _ _ _ p m x c M E hp hc hb he
  have descent (t : K) : E (fun i => x i + t * (c i - x i)) +
      (∑ i, t * (2-t) * p i * (x i - c i)^2) ≤ E x := by
    rw [he]
    refine le_trans (add_le_add (hb _) le_rfl) (le_of_eq ?_)
    unfold cost
    rw [add_assoc,← sum_add_distrib]
    congr 1
    apply sum_congr rfl
    intro i _
    rw [← hc i]
    ring
  refine ⟨descent,?_⟩
  intro hmin
  have h := descent 1
  have h1 : (2:K)-1 = 1 := by ring
  simp only [h1,one_mul] at h
  have hm := hmin (fun i => x i + (c i - x i))
  have nonneg (i : I) (_ : i ∈ (univ : Finset I)) :
      0 ≤ p i * (x i - c i)^2 := mul_nonneg (hp i).le (sq_nonneg _)
  have hz : (∑ i, p i * (x i - c i)^2) = 0 := by
    apply le_antisymm _ (sum_nonneg nonneg)
    linarith only [h, hm]
  funext i
  have hi := (sum_eq_zero_iff_of_nonneg nonneg).mp hz i (mem_univ i)
  have hi' := (mul_eq_zero.mp hi).resolve_left (hp i).ne'
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hi')
