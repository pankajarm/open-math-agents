import OMAStatements.S_mo_482098
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_482098.main := by
  refine ⟨?_, ?_⟩
  · intro R S M _ _ _ _ _ _ _
    refine ⟨⟨KaehlerDifferential.linearMapEquivDerivation R S⟩, ?_⟩
    intro d
    refine ⟨d.liftKaehlerDifferential, ?_, ?_⟩
    · intro x
      exact Derivation.liftKaehlerDifferential_comp_D d x
    · intro g hg
      apply Derivation.liftKaehlerDifferential_unique
      ext x
      exact (hg x).trans (Derivation.liftKaehlerDifferential_comp_D d x).symm
  · intro R S _ _ _ _
    infer_instance
