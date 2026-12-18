import OMAStatements.S_mo_371196

open CategoryTheory AlgebraicGeometry

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_371196.main) := by
  intro hmain
  let R := ULift ℤ
  have : IsDomain R := MulEquiv.isDomain ℤ (ULift.ringEquiv (R := ℤ)).toMulEquiv
  have : IsNoetherianRing R := isNoetherianRing_of_ringEquiv ℤ (ULift.ringEquiv (R := ℤ)).symm
  let S : Scheme := Spec (CommRingCat.of R)
  let U₀ : S.Opens := PrimeSpectrum.basicOpen (ULift.up (2 : ℤ) : R)
  let X : Scheme := U₀.toScheme
  let f : X ⟶ S := U₀.ι
  have h2ne : (ULift.up (2 : ℤ) : R) ≠ 0 := by
    intro h
    have := congrArg ULift.down h
    norm_num at this
  have h2prime : Prime (ULift.up (2 : ℤ) : R) :=
    (MulEquiv.prime_iff (ULift.ringEquiv (R := ℤ)).symm.toMulEquiv).mpr Int.prime_two
  let s : S := ⟨Ideal.span {ULift.up (2 : ℤ)}, Ideal.span_singleton_prime h2ne |>.mpr h2prime⟩
  have hs_not_U₀ : s ∉ U₀ := fun hs => hs (Ideal.subset_span rfl)
  let η : S := ⟨⊥, Ideal.isPrime_bot⟩
  have hη_U₀ : η ∈ U₀ := h2ne
  have hlocNoeth : IsLocallyNoetherian S := inferInstance
  have hflat : Flat f := inferInstance
  have hsep : IsSeparated f := inferInstance
  have hlft : LocallyOfFiniteType f := inferInstance
  have hqc : QuasiCompact f := by
    have : CompactSpace X := isCompact_iff_compactSpace.mp
      (PrimeSpectrum.isCompact_basicOpen (ULift.up (2 : ℤ) : R))
    infer_instance
  have hgen : ∀ η' : S, η' ∈ genericPoints S →
      GeometricallyConnected (f.fiberToSpecResidueField η') := by
    intro η' hη'
    have hη'_U₀ : η' ∈ U₀ := by
      have : IrreducibleSpace S := PrimeSpectrum.irreducibleSpace
      have hspec : closure ({η'} : Set S) = Set.univ :=
        Set.eq_univ_of_univ_subset (hη'.2 (IrreducibleSpace.isIrreducible_univ S) (Set.subset_univ _))
      have hmem : η ∈ closure ({η'} : Set S) := hspec.symm ▸ Set.mem_univ η
      obtain ⟨x, hxU, hxη⟩ := mem_closure_iff.mp hmem U₀ U₀.isOpen hη_U₀
      rwa [Set.mem_singleton_iff.mp hxη] at hxU
    have hsurj : Surjective (f.fiberToSpecResidueField η') := by
      refine ⟨fun y => ?_⟩
      have hrange : η' ∈ Set.range f.base := by
        rw [Scheme.Opens.range_ι]
        exact hη'_U₀
      obtain ⟨x, hx⟩ := hrange
      have hfy : (S.fromSpecResidueField η') y = η' := by
        have := S.range_fromSpecResidueField η'
        have hy : (S.fromSpecResidueField η') y ∈ Set.range (S.fromSpecResidueField η') := ⟨y, rfl⟩
        rw [this] at hy
        exact Set.mem_singleton_iff.mp hy
      obtain ⟨z, hz1, hz2⟩ := Scheme.Pullback.exists_preimage_pullback x y (hx.trans hfy.symm)
      exact ⟨z, hz2⟩
    have : IsOpenImmersion (f.fiberToSpecResidueField η') := by
      unfold Scheme.Hom.fiberToSpecResidueField
      exact MorphismProperty.pullback_snd (P := @IsOpenImmersion) f (S.fromSpecResidueField η')
        (inferInstance : IsOpenImmersion f)
    have hiso : IsIso (f.fiberToSpecResidueField η') :=
      IsOpenImmersion.isIso (f.fiberToSpecResidueField η')
    constructor
    intro K _ g Z fst snd hpb
    have : IsIso (Limits.pullback.snd (f.fiberToSpecResidueField η') g) := inferInstance
    have : IsIso snd := by
      rw [← hpb.isoPullback_hom_snd]
      infer_instance
    have : ConnectedSpace (Spec (CommRingCat.of K)) :=
      PrimeSpectrum.irreducibleSpace.connectedSpace
    let e := (TopCat.homeoOfIso (Scheme.forgetToTop.mapIso (asIso snd))).symm
    exact e.surjective.connectedSpace e.continuous
  have hprop_s : IsProper (f.fiberToSpecResidueField s) := by
    have : IsEmpty (f.fiber s) := by
      refine ⟨fun x => hs_not_U₀ ?_⟩
      have hx : f.fiberι s x ∈ Set.range (f.fiberι s) := ⟨x, rfl⟩
      rw [f.range_fiberι s] at hx
      have hmem : s ∈ Set.range f.base := ⟨f.fiberι s x, hx⟩
      rwa [Scheme.Opens.range_ι] at hmem
    infer_instance
  obtain ⟨U, hsU, hpropU⟩ := hmain X S f s hlocNoeth hflat hsep hlft hqc hgen hprop_s
  have hclosed : IsClosed (Set.range (f ∣_ U).base) := by
    have hcm : IsClosedMap (f ∣_ U).base :=
      MorphismProperty.universally_le _ (f ∣_ U) UniversallyClosed.universally_isClosedMap
    exact hcm.isClosed_range
  have hspec : s ∈ closure ({η} : Set S) := by
    rw [mem_closure_iff]
    intro V hV hsV
    obtain ⟨_, ⟨r, rfl⟩, hsr, hrV⟩ :=
      PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hsV hV
    have hrne : r ≠ 0 := fun hr0 => hsr (hr0 ▸ s.asIdeal.zero_mem)
    exact ⟨η, hrV hrne, rfl⟩
  have hηU : η ∈ U := by
    obtain ⟨x, hxU, hxη⟩ := mem_closure_iff.mp hspec U U.isOpen hsU
    rwa [Set.mem_singleton_iff.mp hxη] at hxU
  let sU : U.toScheme := ⟨s, hsU⟩
  let ηU : U.toScheme := ⟨η, hηU⟩
  have hη_range : ηU ∈ Set.range (f ∣_ U).base := by
    let ηX : X := ⟨η, hη_U₀⟩
    have hmem : ηX ∈ f ⁻¹ᵁ U := hηU
    let ηXU : (f ⁻¹ᵁ U).toScheme := ⟨ηX, hmem⟩
    refine ⟨ηXU, ?_⟩
    apply Subtype.ext
    have hcomm : U.ι ((f ∣_ U) ηXU) = f ((f ⁻¹ᵁ U).ι ηXU) := by
      rw [← Scheme.Hom.comp_apply, morphismRestrict_ι, Scheme.Hom.comp_apply]
    exact hcomm
  have hs_cl : sU ∈ closure ({ηU} : Set U.toScheme) := by
    rw [mem_closure_iff]
    intro V hV hsV
    obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.mp hV
    obtain ⟨x, hxW, hxη⟩ := mem_closure_iff.mp hspec W hW hsV
    rw [Set.mem_singleton_iff.mp hxη] at hxW
    exact ⟨ηU, hxW, rfl⟩
  have hs_range : sU ∈ Set.range (f ∣_ U).base :=
    hclosed.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr hη_range) hs_cl
  obtain ⟨y, hy⟩ := hs_range
  have hs_U₀ : s ∈ U₀ := by
    have hcomm : U.ι ((f ∣_ U) y) = f ((f ⁻¹ᵁ U).ι y) := by
      rw [← Scheme.Hom.comp_apply, morphismRestrict_ι, Scheme.Hom.comp_apply]
    have hfy : f ((f ⁻¹ᵁ U).ι y) = s := by
      rw [← hcomm, hy]
      rfl
    have hmem : s ∈ Set.range f.base := ⟨(f ⁻¹ᵁ U).ι y, hfy⟩
    rwa [Scheme.Opens.range_ι] at hmem
  exact hs_not_U₀ hs_U₀
