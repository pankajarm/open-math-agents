import OMAStatements.S_mo_355093
import Mathlib.Tactic

theorem OMA.solution : type_of% @OMA.S_mo_355093.main := by
  constructor
  · exact ⟨1, by decide, by decide⟩
  · rintro d ⟨t, ht, rfl⟩
    revert ht
    revert t
    decide
