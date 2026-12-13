import OMAStatements.S_mo_355826
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_355826.main := by
  intro n R1 R2 Ric T h1 h2
  have e1 : (∑ j : Fin n, ∑ k : Fin n, ∑ p : Fin n, R1 j k p j * T k p)
      = ∑ k : Fin n, ∑ p : Fin n, Ric p k * T k p := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_mul, h1]
  have e2 : (∑ j : Fin n, ∑ k : Fin n, ∑ q : Fin n, R2 j k k q * T q j)
      = ∑ j : Fin n, ∑ q : Fin n, Ric j q * T q j := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← Finset.sum_mul, h2]
  rw [e1, e2, Finset.sum_comm, sub_self]
