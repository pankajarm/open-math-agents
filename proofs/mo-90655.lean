import OMAStatements.S_mo_90655
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_90655.main := by
  intro k H _ _ _ S
  classical
  refine ⟨⟨Rep.indResAdjunction k S.subtype⟩, ⟨Rep.resIndAdjunction k S⟩,
    ⟨Rep.indCoindNatIso k S⟩, ?_⟩
  intro A hA
  have : Module.Finite k (MonoidAlgebra k H) :=
    Module.Finite.equiv (MonoidAlgebra.coeffLinearEquiv (M := H) (S := k) k).symm
  have : Module.Finite k (TensorProduct k (MonoidAlgebra k H) A) := inferInstance
  constructor
  · show FiniteDimensional k (Representation.IndV S.subtype A.ρ)
    infer_instance
  · show FiniteDimensional k (Representation.coindV S.subtype A.ρ)
    infer_instance
