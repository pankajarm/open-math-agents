import OMAStatements.S_mo_334710
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_334710.main := by
  intro K _ _ θ
  have fwd : IsIntegral ℤ θ →
      (minpoly ℚ θ).Monic ∧ (minpoly ℤ θ).Monic ∧
        minpoly ℚ θ = (minpoly ℤ θ).map (algebraMap ℤ ℚ) := by
    intro h
    refine ⟨minpoly.monic (h.tower_top), minpoly.monic h, ?_⟩
    exact minpoly.isIntegrallyClosed_eq_field_fractions' ℚ h
  refine ⟨fwd, ⟨fun h => ⟨minpoly ℤ θ, (fwd h).2.1, (fwd h).2.2.symm⟩, ?_⟩⟩
  rintro ⟨f, hf, hmap⟩
  refine ⟨f, hf, ?_⟩
  have h0 : Polynomial.aeval θ (f.map (algebraMap ℤ ℚ)) = 0 := by
    rw [hmap]; exact minpoly.aeval ℚ θ
  rw [Polynomial.aeval_map_algebraMap] at h0
  rwa [Polynomial.aeval_def] at h0
