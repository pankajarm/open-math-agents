import OMAStatements.S_mo_167807
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_167807.main := by
  intro V _ _ L s hs
  constructor
  · intro h x y hxy
    obtain ⟨a, rfl⟩ := h x
    obtain ⟨b, rfl⟩ := h y
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hxy
    rw [mul_right_cancel₀ hs.ne' hxy]
  · intro h x
    refine ⟨L x / L s, h ?_⟩
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hs.ne']
