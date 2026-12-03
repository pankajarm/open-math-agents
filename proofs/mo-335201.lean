import OMAStatements.S_mo_335201
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_335201.main := by
  intro A B _ s d₀ d₁ ba bb h0 h1 hs hb a b
  have key : ∀ x y, ba (s x) y = 0 := by
    intro x y
    have := hb x y
    rw [hs, hs, h0, h1] at this
    simpa using this
  rw [← h0 a]
  exact key _ _
