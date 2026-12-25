import OMAStatements.S_mo_474312

namespace OMA.S_mo_474312.Sol5

open scoped TensorProduct

theorem key (C B : Type) [Field C] [Algebra ℚ C] [CommRing B] [Algebra ℚ B]
    (f : C →ₗ[ℚ] ℚ) (c : C) (b : B) :
    ((TensorProduct.lid ℚ B).toLinearMap ∘ₗ TensorProduct.map f LinearMap.id) (c ⊗ₜ[ℚ] b)
      = f c • b := by
  simp

theorem part3 (C B : Type) [Field C] [Algebra ℚ C] [CommRing B] [Algebra ℚ B] [Nontrivial B]
    (ωinf : C) (ωp : B) (h : ωinf ∉ Set.range (algebraMap ℚ C)) :
    (ωinf ⊗ₜ[ℚ] ωp : C ⊗[ℚ] B) ≠ (1 : C) ⊗ₜ[ℚ] (1 : B) := by
  intro he
  have h1 : (1 : C) ∉ Submodule.span ℚ {ωinf} := by
    intro hm
    rw [Submodule.mem_span_singleton] at hm
    obtain ⟨r, hr⟩ := hm
    have hr0 : r ≠ 0 := by
      rintro rfl; simp at hr
    apply h
    refine ⟨r⁻¹, ?_⟩
    rw [Algebra.algebraMap_eq_smul_one, ← hr, smul_smul, inv_mul_cancel₀ hr0, one_smul]
  obtain ⟨f, hf1, hfp⟩ := Submodule.exists_dual_map_eq_bot_of_notMem h1 inferInstance
  have hx : f ωinf = 0 := by
    have : f ωinf ∈ (Submodule.span ℚ {ωinf}).map f :=
      Submodule.mem_map_of_mem (Submodule.mem_span_singleton_self _)
    rw [hfp] at this
    simpa using this
  have := congrArg ((TensorProduct.lid ℚ B).toLinearMap ∘ₗ TensorProduct.map f LinearMap.id) he
  rw [key, key, hx, zero_smul, Algebra.smul_def, mul_one] at this
  exact (algebraMap ℚ B).injective.ne hf1 (by simpa using this.symm)

end OMA.S_mo_474312.Sol5

open OMA.S_mo_474312.Sol5 in
theorem OMA.solution : type_of% @OMA.S_mo_474312.main := by
  refine ⟨?_, ?_, part3⟩
  · intro C B _ _ _ _ VB Vet VdR VB' Vet' VdR' _ _ _ _ _ _ _ _ _ _ _ _ a b c a' b' c' fB fet fdR h1 h2 h3
    intro ab ab' x
    show LinearMap.lTensor B fdR (b (LinearMap.lTensor B a.toLinearMap x)) =
      b' (LinearMap.lTensor B a'.toLinearMap (LinearMap.lTensor B fB x))
    rw [h2]
    congr 1
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp,
      ← LinearMap.lTensor_comp]
    congr 2
    ext v
    exact h1 v
  · intro C B _ _ _ _ _ ωinf ωp
    constructor
    · intro he
      have hr : (ωinf : C) ∈ Set.range (algebraMap ℚ C) := by
        by_contra hn
        exact part3 C B _ _ hn he
      obtain ⟨q, hq⟩ := hr
      have hq0 : q ≠ 0 := by
        rintro rfl
        simp at hq
        exact ωinf.ne_zero hq.symm
      refine ⟨Units.mk0 q hq0, hq.symm, ?_⟩
      obtain ⟨f, hf1, -⟩ := Submodule.exists_dual_map_eq_bot_of_notMem
        (p := (⊥ : Submodule ℚ C)) (x := (1 : C)) (by simp) inferInstance
      have := congrArg ((TensorProduct.lid ℚ B).toLinearMap ∘ₗ TensorProduct.map f LinearMap.id) he
      rw [key, key, ← hq, Algebra.algebraMap_eq_smul_one, map_smul, smul_eq_mul] at this
      simp only [Units.val_mk0, Units.val_inv_eq_inv_val]
      rw [Algebra.algebraMap_eq_smul_one]
      have h2 : (q * f 1) • (ωp : B) = f 1 • (1 : B) := this
      rw [mul_comm, mul_smul] at h2
      have h3 := congrArg (fun z : B => (f 1)⁻¹ • z) h2
      simp only [smul_smul, inv_mul_cancel₀ hf1, one_smul] at h3
      rw [← mul_assoc, inv_mul_cancel₀ hf1, one_mul] at h3
      rw [← h3, smul_smul, inv_mul_cancel₀ hq0, one_smul]
    · rintro ⟨q, h1, h2⟩
      rw [h1, h2, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
        TensorProduct.smul_tmul, smul_smul, Units.mul_inv, one_smul]
