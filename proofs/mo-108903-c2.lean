import OMAStatements.S_mo_108903_c2
open IntermediateField

theorem OMA.solution : type_of% @OMA.S_mo_108903_c2.main := by
  intro E _ _ _ _ K A _ j c inj move conj act
  have two (a : A) (ha : a ≠ a⁻¹) (S : Set E) (h1 : j 1 ∈ S) (h2 : j a ∈ S) :
      K ≤ adjoin ℚ S := by
    rw [← IsGalois.fixedField_fixingSubgroup (adjoin ℚ S), IntermediateField.le_iff_le]
    intro σ hσ
    have fix := (IntermediateField.mem_fixingSubgroup_iff _ σ).mp hσ
    by_contra hm
    obtain ⟨b, hb⟩ := act σ hm
    have h := hb 1
    rw [fix _ (subset_adjoin _ _ h1), inv_one, mul_one] at h
    have he := hb a
    rw [fix _ (subset_adjoin _ _ h2), ← inj h, one_mul] at he
    exact ha (inj he)
  refine ⟨⟨?_, ?_⟩, two⟩
  · intro le
    by_contra! hh
    apply move
    apply fixingSubgroup_le le
    rw [IntermediateField.mem_fixingSubgroup_iff]
    apply (forall_mem_adjoin_smul_eq_self_iff ℚ (S := Set.range j) c).mpr
    rintro _ ⟨a, rfl⟩
    rw [AlgEquiv.smul_def, conj, ← hh a]
  · rintro ⟨a, ha⟩
    exact two a ha _ ⟨1,rfl⟩ ⟨a,rfl⟩
