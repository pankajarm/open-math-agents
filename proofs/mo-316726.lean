import OMAStatements.S_mo_316726
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_316726.main := by
  refine ⟨?_, ?_⟩
  · intro l m
    constructor
    · rintro ⟨u, v, hu, hv, rfl, h⟩
      have : v * (l - m) = 0 := by rw [mul_sub, h]; ring
      rcases mul_eq_zero.mp this with h1 | h1
      · exact absurd h1 hv
      · exact sub_eq_zero.mp h1
    · rintro rfl
      exact ⟨1, 1, one_ne_zero, one_ne_zero, rfl, by ring⟩
  · intro l u v hvu _ hu _
    subst hvu
    have : v * (v - 1) = 0 := by rw [mul_sub, ← sq, hu]; ring
    rcases mul_eq_zero.mp this with h1 | h1
    · exact Or.inl ⟨h1, h1⟩
    · have := sub_eq_zero.mp h1
      exact Or.inr ⟨this, this⟩
