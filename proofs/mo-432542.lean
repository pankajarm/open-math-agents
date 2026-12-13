import OMAStatements.S_mo_432542
import Mathlib
-- Credit: @pankajarm
open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_432542.main := by
  intro C _ I ⟨h⟩
  refine ⟨Limits.IsInitial.ofUniqueHom (fun P => ⟨h.to P.X, h.hom_ext _ _⟩) ?_⟩
  intro P m
  ext
  exact h.hom_ext _ _
