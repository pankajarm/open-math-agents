import OMAStatements.S_mo_14179
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_14179.main := by
  intro G H _ _ ρ
  have key : ∀ x y : G, (∃ a, x * ρ a = y) ↔ x⁻¹ * y ∈ ρ.range := by
    intro x y
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨a, by group⟩
    · rintro ⟨a, ha⟩
      exact ⟨a, by rw [ha]; group⟩
  refine ⟨key, ?_⟩
  constructor
  · intro h g
    obtain ⟨a, ha⟩ := h 1 g
    exact ⟨a, by simpa using ha⟩
  · intro h x y
    obtain ⟨a, ha⟩ := h (x⁻¹ * y)
    exact ⟨a, by rw [ha]; group⟩
