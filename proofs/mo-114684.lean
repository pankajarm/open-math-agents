import OMAStatements.S_mo_114684
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_114684.main := by
  intro G H T D _ _ _ _ r d χ w hχ hd
  constructor
  · intro hmax h hh
    exact (hmax h).2 ⟨1, by rw [map_one, hh]⟩
  · intro hk h
    constructor
    · rintro ⟨g, rfl⟩
      exact ⟨χ g, (hd g).symm⟩
    · rintro ⟨t, ht⟩
      obtain ⟨g, rfl⟩ := hχ t
      have : d (h * (r g)⁻¹) = 1 := by
        rw [map_mul, map_inv, hd, ht, mul_inv_cancel]
      obtain ⟨k, hk'⟩ := hk _ this
      exact ⟨k * g, by rw [map_mul, hk', inv_mul_cancel_right]⟩
