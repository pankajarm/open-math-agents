import OMAStatements.S_mo_204298
import Mathlib
-- Credit: @pankajarm

set_option maxRecDepth 20000 in
open OMA.S_mo_204298 in
theorem OMA.helper_204298_perm : (∀ a, X (X a) = a ∧ it Y 4 a = a ∧ it (X ∘ Y) 5 a = a ∧
      Z (Zi a) = a ∧ Zi (Z a) = a ∧ it (comm X X) 3 a = a) ∧
    ¬ (∀ a, it (comm Z Zi) 3 a = a) := by
  refine ⟨?_, ?_⟩
  · intro a
    fin_cases a <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide
  · intro h
    have h1 := h 1
    revert h1
    decide

theorem OMA.solution : type_of% @OMA.S_mo_204298.main := by
  refine ⟨?_, ?_, OMA.helper_204298_perm⟩
  · intro G m i U V h1 h2 h3 h4 x y
    simp only [OMA.S_mo_204298.undo, OMA.S_mo_204298.word]
    constructor
    · rw [h2, h3, h1, h4]
    · rw [h3, h2, h4, h1]
  · intro A add neg U V h1 h2 h3 x y
    simp only [OMA.S_mo_204298.word]
    rw [h2, h3, h1]
