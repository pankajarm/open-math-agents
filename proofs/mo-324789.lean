import OMAStatements.S_mo_324789
import Mathlib

-- Credit: @pankajarm

open scoped TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_324789.main := by
  intro k V _ _ _ _
  refine ⟨⟨dualTensorHomEquiv k V V, fun φ v w => ?_⟩, ?_⟩
  · simp [dualTensorHomEquiv, dualTensorHom_apply]
  · refine ⟨LinearEquiv.ofFinrankEq _ _ ?_⟩
    simp [Module.finrank_tensorProduct, Module.finrank_linearMap, Subspace.dual_finrank_eq]
