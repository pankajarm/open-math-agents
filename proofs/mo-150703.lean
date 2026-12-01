import OMAStatements.S_mo_150703
import Mathlib

namespace OMA.S_mo_150703

theorem w_main : ∀ (G : Type*) [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [FirstCountableTopology G],
    letI := IsTopologicalAddGroup.rightUniformSpace G
    letI _ : IsUniformAddGroup G := isUniformAddGroup_of_addCommGroup
    T2Space (UniformSpace.Completion G) ∧
      ∃ e : UniformSpace.Completion G ≃+ UniformSpace.Completion (UniformSpace.Completion G),
        Continuous e ∧ Continuous e.symm := by
  intro G _ _ _ _
  letI := IsTopologicalAddGroup.rightUniformSpace G
  letI : IsUniformAddGroup G := isUniformAddGroup_of_addCommGroup
  refine ⟨inferInstance, ?_⟩
  let f : UniformSpace.Completion G →+ UniformSpace.Completion (UniformSpace.Completion G) :=
    UniformSpace.Completion.toCompl
  let g : UniformSpace.Completion (UniformSpace.Completion G) → UniformSpace.Completion G :=
    UniformSpace.Completion.extension id
  have hfg : Function.LeftInverse g f := by
    intro x
    exact UniformSpace.Completion.extension_coe uniformContinuous_id x
  have hgf : Function.RightInverse g f := by
    intro y
    have hcont1 : Continuous (f ∘ g) :=
      (UniformSpace.Completion.uniformContinuous_coe _).continuous.comp
        UniformSpace.Completion.continuous_extension
    have hcont2 : Continuous (id : UniformSpace.Completion (UniformSpace.Completion G) → _) :=
      continuous_id
    have heq : (f ∘ g) = id := by
      apply UniformSpace.Completion.ext hcont1 hcont2
      intro x
      simp [f, g, UniformSpace.Completion.extension_coe uniformContinuous_id]
    exact congrFun heq y
  refine ⟨{ toFun := f, invFun := g, left_inv := hfg, right_inv := hgf, map_add' := f.map_add }, ?_, ?_⟩
  · exact (UniformSpace.Completion.uniformContinuous_coe _).continuous
  · exact UniformSpace.Completion.continuous_extension

end OMA.S_mo_150703

theorem OMA.solution : type_of% @OMA.S_mo_150703.main := @OMA.S_mo_150703.w_main
