import OMAStatements.S_mo_25992_c2
import Mathlib.Algebra.Module.LinearMap.Basic

open OMA.S_mo_25992_c2

theorem OMA.solution : type_of% @OMA.S_mo_25992_c2.main := by
  intro A M N I _ _ _ _ _ i p D L split leib commute horiz
  let F : I → N →+ N := fun r =>
    p.toAddMonoidHom.comp ((L r).comp i.toAddMonoidHom)
  have inj : Function.Injective i := by
    intro y z e
    calc
      y = p (i y) := (split y).symm
      _ = p (i z) := congrArg p e
      _ = z := split z
  have inc (r : I) (y : N) : i (F r y) = L r (i y) := by
    change i (p (L r (i y))) = _
    rw [horiz, split]
  refine ⟨F, ⟨inc, ?_, ?_, ?_⟩, ?_⟩
  · intro r x
    apply inj
    rw [inc, horiz]
  · intro r a y
    apply inj
    rw [inc, map_smul, leib, map_add, map_smul, map_smul, inc]
  · intro r s y
    apply inj
    rw [inc, inc, inc, inc, commute]
  · intro G h
    funext r
    apply AddMonoidHom.ext
    intro y
    apply inj
    rw [h.1, inc]
