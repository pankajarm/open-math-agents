import OMAStatements.S_mo_351910
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_351910.main := by
  refine ⟨?_, ?_⟩
  · intro G A _ _ c ω _ hω
    refine ⟨fun g hg => ?_, fun g => ?_⟩
    · have h := hω g
      rw [hg] at h
      have : ω g * ω g = 1 := by
        calc ω g * ω g = ω g * (ω g)⁻¹ := by rw [← h]
          _ = 1 := mul_inv_cancel _
      rw [pow_two]; exact this
    · rw [map_mul, hω, mul_inv_cancel]
  · refine ⟨ℤˣ, inferInstance, MonoidHom.id _, MonoidHom.id _, fun g => rfl, fun g => ?_, -1, rfl, ?_⟩
    · simp [Int.units_inv_eq_self]
    · decide
