import OMAStatements.S_mo_320652
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_320652.main := by
  intro m v e n
  refine ⟨fun i => by simp only [e, n]; ring, fun i => by simp only [e, n]; ring, ?_, ?_⟩
  · simp only [n]
    rw [Finset.sum_sub_distrib, sub_eq_zero]
    exact Fintype.sum_equiv (Equiv.addRight 1) _ _ (fun _ => rfl)
  · simp only [n]
    rw [Finset.sum_neg_distrib, neg_eq_zero, Finset.sum_sub_distrib, sub_eq_zero]
    exact Fintype.sum_equiv (Equiv.addRight 1) _ _ (fun _ => rfl)
