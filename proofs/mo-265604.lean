import OMAStatements.S_mo_265604
import Mathlib
-- Credit: @pankajarm

open scoped TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_265604.main := by
  intro k A M _ _ _ _ _
  refine ⟨(Algebra.TensorProduct.liftEquiv (R := k) (S := k) (A := A) (B := Aᵐᵒᵖ)
    (C := Module.End k M)).symm.trans (Equiv.subtypeEquivRight (fun _ => Iff.rfl)), ?_⟩
  intro φ
  rfl
