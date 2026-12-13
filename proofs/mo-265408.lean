import OMAStatements.S_mo_265408
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_265408 in
theorem OMA.solution : type_of% @OMA.S_mo_265408.main := by
  intro R A I _ _ _ L
  refine ⟨{ bracket := fun X Y t => L.bracket (X t) (Y t)
            anchor := fun X f t => L.anchor (X t) (f t)
            bracket_add_left := ?_
            bracket_add_right := ?_
            bracket_self := ?_
            jacobi := ?_
            anchor_add_left := ?_
            anchor_smul_left := ?_
            anchor_add_right := ?_
            anchor_mul_right := ?_
            leibniz := ?_
            anchor_bracket := ?_ }, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  · intro X Y Z; funext t; exact L.bracket_add_left _ _ _
  · intro X Y Z; funext t; exact L.bracket_add_right _ _ _
  · intro X; funext t; exact L.bracket_self _
  · intro X Y Z; funext t; exact L.jacobi _ _ _
  · intro X Y r; funext t; exact L.anchor_add_left _ _ _
  · intro r s X; funext t; exact L.anchor_smul_left _ _ _
  · intro X r s; funext t; exact L.anchor_add_right _ _ _
  · intro X r s; funext t; exact L.anchor_mul_right _ _ _
  · intro X Y r; funext t; exact L.leibniz _ _ _
  · intro X Y r; funext t; exact L.anchor_bracket _ _ _
