import OMAStatements.S_mo_344807
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_344807.main := by
  refine ⟨?_, ?_⟩
  · intro k K V _ _ _ _ _ _ _ _ hadd hsemi
    have hzero : ∀ σ : K ≃ₐ[k] K, σ • (0 : V) = 0 := by
      intro σ
      have h := hadd σ 0 0
      rw [add_zero] at h
      have h2 : σ • (0 : V) + σ • (0 : V) - σ • (0 : V) = σ • (0 : V) - σ • (0 : V) := by
        rw [← h]
      simpa using h2
    refine ⟨{ carrier := {v | ∀ σ : K ≃ₐ[k] K, σ • v = v}
              zero_mem' := hzero
              add_mem' := ?_
              smul_mem' := ?_ }, fun v => Iff.rfl⟩
    · intro u v hu hv σ
      simp only [Set.mem_setOf_eq] at hu hv ⊢
      rw [hadd, hu, hv]
    · intro c v hv σ
      simp only [Set.mem_setOf_eq] at hv ⊢
      rw [← algebraMap_smul K c v, hsemi, AlgEquiv.commutes, hv σ]
  · intro k K V W _ _ _ _ _ _ _ _ _ f hf v hv σ
    rw [← hf, hv σ]
