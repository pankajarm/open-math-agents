import OMAStatements.S_mo_446253
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_446253.main := by
  intro G H _ _ _ π b
  refine ⟨?_, ?_, ?_⟩
  · intro g
    refine Isometry.of_dist_eq fun v w => ?_
    rw [dist_eq_norm, dist_eq_norm, add_sub_add_right_eq_sub, ← map_sub,
      LinearIsometryEquiv.norm_map]
  · constructor
    · rintro ⟨h1, -⟩ g h
      have := h1 g h 0
      simpa [map_mul, add_comm] using this
    · intro hc
      have hb1 : b 1 = 0 := by
        have := hc 1 1
        simp only [mul_one, map_one, LinearIsometryEquiv.coe_one, id_eq] at this
        simpa using this
      refine ⟨fun g h v => ?_, fun v => ?_⟩
      · rw [hc g h, map_mul, LinearIsometryEquiv.coe_mul, Function.comp_apply, map_add]
        abel
      · simp [hb1]
  · constructor
    · rintro ⟨v₀, hv⟩
      exact ⟨v₀, fun g => eq_sub_of_add_eq' (hv g)⟩
    · rintro ⟨v₀, hv⟩
      exact ⟨v₀, fun g => by rw [hv g]; abel⟩
