import OMAStatements.S_mo_199774
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_199774 in
theorem OMA.solution : type_of% @OMA.S_mo_199774.main := by
  intro R V _ _ _ N
  refine ⟨?_, fun g₁ g₂ => ?_, ?_, fun σ τ => ?_, fun g σ => ?_⟩
  · exact PiTensorProduct.map_id
  · exact PiTensorProduct.map_comp _ _
  · ext x
    simp [permAction]
    rfl
  · apply PiTensorProduct.ext
    ext v
    simp [permAction]
    rfl
  · apply PiTensorProduct.ext
    ext v
    simp [permAction, diagAction, PiTensorProduct.reindex_tprod, PiTensorProduct.map_tprod]
