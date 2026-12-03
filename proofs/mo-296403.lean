import OMAStatements.S_mo_296403
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_296403.main := by
  intro p h0 h1
  refine ⟨fun c => ?_, ?_⟩
  · rcases le_total p (1 - p) with h | h
    · rw [min_eq_left h]
      rcases abs_cases (1 - c) with ⟨h2, _⟩ | ⟨h2, _⟩ <;> rcases abs_cases c with ⟨h3, _⟩ | ⟨h3, _⟩ <;>
        rw [h2, h3] <;> nlinarith
    · rw [min_eq_right h]
      rcases abs_cases (1 - c) with ⟨h2, _⟩ | ⟨h2, _⟩ <;> rcases abs_cases c with ⟨h3, _⟩ | ⟨h3, _⟩ <;>
        rw [h2, h3] <;> nlinarith
  · rcases le_total p (1 - p) with h | h
    · exact ⟨0, by rw [min_eq_left h]; simp⟩
    · exact ⟨1, by rw [min_eq_right h]; simp⟩
