import OMAStatements.S_mo_453356
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_453356.main := by
  intro a b h
  rcases h with h | h
  · exact ⟨0, 1 / a, by field_simp; ring⟩
  · exact ⟨-1 / b, 0, by field_simp; ring⟩
