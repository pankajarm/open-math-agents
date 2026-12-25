import OMAStatements.S_mo_193886

namespace OMA.S_mo_193886.Sol3

theorem gal_sub (K : Type) [Field K] [IsAlgClosed K] :
    Subsingleton (Field.absoluteGaloisGroup K) := by
  change Subsingleton (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)
  constructor
  intro σ τ
  apply AlgEquiv.ext
  intro x
  obtain ⟨y, rfl⟩ :=
    (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := K) (K := AlgebraicClosure K)).2 x
  rw [AlgEquiv.commutes, AlgEquiv.commutes]

theorem roots (K : Type) [Field K] [IsAlgClosed K] (m : ℕ) (hm : m ≠ 0) (x : Kˣ) :
    ∃ y : Kˣ, y ^ m = x := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (x : K) (Nat.pos_of_ne_zero hm)
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [zero_pow hm] at hz
    exact x.ne_zero hz.symm
  refine ⟨Units.mk0 z hz0, ?_⟩
  ext
  simp [hz]

theorem count_alg : Countable (AlgebraicClosure ℚ) := by
  rw [← Cardinal.mk_le_aleph0_iff]
  have := @Algebra.IsAlgebraic.cardinalMk_le_max ℚ _ _ (AlgebraicClosure ℚ) _ _ (AlgebraicClosure.instAlgebra ℚ) inferInstance (AlgebraicClosure.isAlgebraic ℚ)
  simpa using this

end OMA.S_mo_193886.Sol3

open OMA.S_mo_193886.Sol3 in
theorem OMA.solution : type_of% @OMA.S_mo_193886.main := by
  have h1 := gal_sub (AlgebraicClosure ℚ)
  have h2 := gal_sub ℂ
  refine ⟨⟨h1, h2⟩, ⟨fun A n => isZero_groupCohomology_succ_of_subsingleton A n,
    fun A n => isZero_groupCohomology_succ_of_subsingleton A n⟩,
    fun m hm => ⟨roots _ m hm, roots _ m hm⟩, ?_⟩
  rintro ⟨e⟩
  have hc := count_alg
  have hu : Countable (AlgebraicClosure ℚ)ˣ := Function.Injective.countable (f := fun u : (AlgebraicClosure ℚ)ˣ => (u : AlgebraicClosure ℚ)) (fun a b h => Units.ext h)
  have hC : Countable ℂˣ := Function.Injective.countable e.symm.injective
  have hCC : Countable ℂ := by
    have : (Set.univ : Set ℂ) ⊆ insert 0 (Set.range ((↑) : ℂˣ → ℂ)) := by
      intro z _
      by_cases hz : z = 0
      · exact Or.inl hz
      · exact Or.inr ⟨Units.mk0 z hz, rfl⟩
    have hs : (insert (0 : ℂ) (Set.range ((↑) : ℂˣ → ℂ))).Countable :=
      (Set.countable_range _).insert 0
    exact Set.countable_univ_iff.1 (hs.mono this)
  have := Cardinal.mk_le_aleph0_iff.2 hCC
  rw [Cardinal.mk_complex] at this
  exact absurd this (not_le.2 Cardinal.aleph0_lt_continuum)
