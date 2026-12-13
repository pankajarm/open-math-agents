import OMAStatements.S_mo_270497
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_270497.main := by
  refine ⟨fun G _ _ => ?_, fun G _ _ => ?_⟩
  · rw [← Nat.card_eq_fintype_card]
    exact Group.exponent_dvd_nat_card
  · rw [← Nat.card_eq_fintype_card]
    exact ⟨fun h => IsCyclic.exponent_eq_card, fun h => IsCyclic.of_exponent_eq_card h⟩
