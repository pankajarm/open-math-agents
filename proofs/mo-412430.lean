import OMAStatements.S_mo_412430
import Mathlib

open ContinuousLinearMap in
theorem OMA.solution : type_of% @OMA.S_mo_412430.main := by
  intro A H K _ _ _ _ _ _ _ φ κ V hV
  refine ⟨(κ : Unitization ℂ A →⋆ₙₐ[ℂ] (K →L[ℂ] K)).comp
    (Unitization.inrNonUnitalStarAlgHom ℂ A), ?_, ?_⟩
  · rw [ContinuousLinearMap.isometry_iff_adjoint_comp_self]
    have h := hV 0 1
    simp only [map_zero, Unitization.inr_zero, add_zero, Unitization.inl_one, map_one,
      one_smul, zero_add] at h
    rwa [ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp] at h
  · intro a
    have h := hV a 0
    simp only [Unitization.inl_zero, zero_add, zero_smul, add_zero] at h
    simpa using h
