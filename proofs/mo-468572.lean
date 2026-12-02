import OMAStatements.S_mo_468572
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_468572.main := by
  intro A _ _ _
  refine ⟨fun x z => ?_, fun I => ?_⟩
  · rw [WeakDual.CharacterSpace.mem_spectrum_iff_exists]
    constructor
    · rintro ⟨f, hf⟩
      exact ⟨WeakDual.CharacterSpace.equivAlgHom f, hf⟩
    · rintro ⟨f, hf⟩
      exact ⟨WeakDual.CharacterSpace.equivAlgHom.symm f, hf⟩
  · constructor
    · intro hI
      refine ⟨I.toCharacterSpace, ?_, ?_⟩
      · have hle : I ≤ RingHom.ker I.toCharacterSpace := fun a ha =>
          (RingHom.mem_ker).2 (I.toCharacterSpace_apply_eq_zero_of_mem ha)
        have hne : RingHom.ker I.toCharacterSpace ≠ ⊤ := by
          intro h
          have h1 : (1 : A) ∈ RingHom.ker I.toCharacterSpace := h ▸ Submodule.mem_top
          rw [RingHom.mem_ker, map_one] at h1
          exact one_ne_zero h1
        exact ((hI.eq_of_le hne hle).symm)
      · intro ψ hψ
        have key : ∀ φ ψ : WeakDual.characterSpace ℂ A, RingHom.ker φ = RingHom.ker ψ → φ = ψ := by
          intro φ ψ h
          ext x
          have hx : x - algebraMap ℂ A (φ x) ∈ RingHom.ker φ := by
            rw [RingHom.mem_ker, map_sub, AlgHomClass.commutes]; simp
          rw [h, RingHom.mem_ker, map_sub, AlgHomClass.commutes] at hx
          simp only [Algebra.algebraMap_self, RingHom.id_apply] at hx
          exact (sub_eq_zero.1 hx).symm
        apply key
        rw [hψ]
        have hle : I ≤ RingHom.ker I.toCharacterSpace := fun a ha =>
          (RingHom.mem_ker).2 (I.toCharacterSpace_apply_eq_zero_of_mem ha)
        have hne : RingHom.ker I.toCharacterSpace ≠ ⊤ := by
          intro h
          have h1 : (1 : A) ∈ RingHom.ker I.toCharacterSpace := h ▸ Submodule.mem_top
          rw [RingHom.mem_ker, map_one] at h1
          exact one_ne_zero h1
        exact hI.eq_of_le hne hle
    · rintro ⟨φ, hφ, -⟩
      rw [← hφ]
      apply RingHom.ker_isMaximal_of_surjective
      intro z
      exact ⟨algebraMap ℂ A z, by rw [AlgHomClass.commutes]; rfl⟩

