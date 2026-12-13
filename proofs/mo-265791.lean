import OMAStatements.S_mo_265791
import Mathlib

-- Credit: @pankajarm

open IntermediateField

theorem OMA.galois_union_aux1 (K L : Type) [Field K] [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L] (x : L) :
    ∃ E : IntermediateField K L, FiniteDimensional K E ∧ x ∈ E :=
  ⟨K⟮x⟯, IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x),
    IntermediateField.mem_adjoin_simple_self K x⟩

theorem OMA.galois_union_aux2 (K L : Type) [Field K] [Field L] [Algebra K L]
    [IsGalois K L] (x : L) :
    ∃ E : IntermediateField K L, FiniteDimensional K E ∧ IsGalois K E ∧ x ∈ E := by
  have hfin : FiniteDimensional K K⟮x⟯ :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
  refine ⟨normalClosure K K⟮x⟯ L, inferInstance, inferInstance, ?_⟩
  exact IntermediateField.le_normalClosure K⟮x⟯ (IntermediateField.mem_adjoin_simple_self K x)

theorem OMA.solution : type_of% @OMA.S_mo_265791.main :=
  ⟨fun K L _ _ _ _ x => OMA.galois_union_aux1 K L x,
   fun K L _ _ _ _ x => OMA.galois_union_aux2 K L x⟩
