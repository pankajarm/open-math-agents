import OMAStatements.S_mo_446179
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_446179.main := by
  intro p q r s
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro h
      have h1 := h 1 0 0 1
      have h2 := h 0 1 0 1
      simp only [Prod.mk.injEq] at h1 h2
      constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]
    · rintro ⟨rfl, rfl⟩ a b c d
      simp only [Prod.mk.injEq]
      constructor <;> ring
  · intro a b
    constructor
    · intro h
      have h1 := h 0 1
      have h2 := h 1 0
      constructor <;> linarith
    · rintro ⟨rfl, rfl⟩ c d
      ring
  · intro a b
    simp only [Prod.mk.injEq, true_and]
    ring
