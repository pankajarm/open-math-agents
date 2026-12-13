import OMAStatements.S_mo_407854
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_407854.main := by
  intro G _
  refine ⟨?_, ?_, ?_⟩
  · intro x
    induction x using QuotientGroup.induction_on with
    | H z => exact ⟨z, rfl⟩
  · exact Abelianization.ker_of G
  · intro A _
    constructor
    · intro F1 F2 h
      exact Abelianization.hom_ext F1 F2 h
    · intro g
      exact ⟨Abelianization.lift g, MonoidHom.ext fun x => Abelianization.lift_apply_of g x⟩
