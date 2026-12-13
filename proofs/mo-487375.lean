import OMAStatements.S_mo_487375
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_487375.main := by
  intro K V _ _ _ r g σ x
  induction x using PiTensorProduct.induction_on with
  | smul_tprod c f =>
    simp only [map_smul, PiTensorProduct.reindex_tprod, PiTensorProduct.map_tprod]
  | add x y hx hy => simp only [map_add, hx, hy]
