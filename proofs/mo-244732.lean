import OMAStatements.S_mo_244732
import Mathlib
-- Credit: @pankajarm
open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_244732.main := by
  intro C _
  constructor
  · intro h
    refine ⟨fun X Y ⟨e⟩ => (h X Y e).1, fun X e => ?_⟩
    obtain ⟨hh, he⟩ := h X X e
    ext
    simpa using he
  · rintro ⟨h1, h2⟩ X Y e
    obtain rfl := h1 X Y ⟨e⟩
    refine ⟨rfl, ?_⟩
    rw [h2 X e]
    simp
