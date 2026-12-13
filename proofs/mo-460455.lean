import OMAStatements.S_mo_460455
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_460455.main := by
  refine ⟨fun A _ _ u a => spectrum.units_conjugate, fun H _ _ u J => ?_⟩
  let K : H ≃ₛₗᵢ[starRingEnd ℂ] H := J.trans u
  exact ⟨K.trans K, fun x => rfl⟩
