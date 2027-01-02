import OMAStatements.S_mo_328156_c2

open OMA.S_mo_328156_c2 AlgebraicGeometry CategoryTheory Set Topology TopologicalSpace
namespace ModularRegular

private lemma finiteTypeNoeth (A : CommRingCat.{0}) (i : Z ⟶ A) (hi : i.hom.FiniteType) :
    IsNoetherianRing A := by
  letI : Algebra ℤ A := i.hom.toAlgebra
  haveI : Algebra.FiniteType ℤ A := hi
  exact Algebra.FiniteType.isNoetherianRing ℤ A

private lemma spreadOpen (A : CommRingCat.{0}) [IsNoetherianRing A]
    (sg : StableUnderGeneralization (affineReg A)) (sp : spread A) : IsOpen (affineReg A) := by
  have claim (T : Closeds (PrimeSpectrum A)) : IsClosed ((T : Set _) \ affineReg A) := by
    apply wellFounded_lt.induction T; clear T
    intro T ih
    by_cases em : T = ⊥
    · simp [em]
    by_cases h : IsPreirreducible (T : Set (PrimeSpectrum A))
    · have irr : IsIrreducible (T : Set (PrimeSpectrum A)) := ⟨Closeds.coe_nonempty.mpr em,h⟩
      have gen := irr.isGenericPoint_genericPoint T.isClosed
      by_cases hp : irr.genericPoint ∈ affineReg A
      · obtain ⟨U,hu,hpU,hU⟩ := sp _ hp
        let F : Closeds (PrimeSpectrum A) := ⟨Uᶜ,hu.isClosed_compl⟩
        have hlt : T ⊓ F < T := by
          apply inf_lt_left.mpr
          intro le
          exact (show irr.genericPoint ∈ Uᶜ from le gen.mem) hpU
        have eq : (T : Set (PrimeSpectrum A)) \ affineReg A = ((T ⊓ F : Closeds _) : Set (PrimeSpectrum A)) \ affineReg A := by
          ext q
          constructor
          · rintro ⟨hq,hn⟩
            refine ⟨⟨hq,?_⟩,hn⟩
            intro hqU
            exact hn (hU q hqU ((PrimeSpectrum.le_iff_specializes _ _).mpr (gen.specializes hq)))
          · rintro ⟨⟨hq,_⟩,hn⟩
            exact ⟨hq,hn⟩
        rw [eq]
        exact ih _ hlt
      · have eq : (T : Set (PrimeSpectrum A)) \ affineReg A = T := by
          exact Set.Subset.antisymm sdiff_subset (fun q hq => ⟨hq,fun hr => hp (sg (gen.specializes hq) hr)⟩)
        rw [eq]
        exact T.isClosed
    · simp only [isPreirreducible_iff_isClosed_union_isClosed, not_forall, not_or] at h
      obtain ⟨U,V,hU,hV,hsub,h1,h2⟩ := h
      let U' : Closeds (PrimeSpectrum A) := ⟨U,hU⟩
      let V' : Closeds (PrimeSpectrum A) := ⟨V,hV⟩
      have htu := ih (T ⊓ U') (inf_lt_left.mpr h1)
      have htv := ih (T ⊓ V') (inf_lt_left.mpr h2)
      have eq : (T : Set (PrimeSpectrum A)) = (T : Set (PrimeSpectrum A)) ∩ U ∪ (T : Set (PrimeSpectrum A)) ∩ V := by
        rw [← Set.inter_union_distrib_left,Set.inter_eq_self_of_subset_left hsub]
      rw [eq,Set.union_sdiff_distrib]
      exact htu.union htv
  rw [← isClosed_compl_iff]
  simpa only [Closeds.coe_top, Set.compl_eq_univ_sdiff] using claim ⊤

private lemma affineAt (A : CommRingCat.{0}) (X : Scheme.{0})
    (j : Spec A ⟶ X) [IsOpenImmersion j] (p : PrimeSpectrum A) :
    j p ∈ regular X ↔ p ∈ affineReg A := by
  haveI h (x : Spec A) : IsIso (j.stalkMap x) := inferInstance
  letI := h p
  let e := ((asIso (j.stalkMap p)) ≪≫ Spec.stalkIso A p).commRingCatIsoToRingEquiv
  constructor
  · intro h
    letI : IsRegularLocalRing (X.presheaf.stalk (j p)) := h
    exact IsRegularLocalRing.of_ringEquiv e
  · intro h
    letI : IsRegularLocalRing (Localization.AtPrime p.asIdeal) := h
    exact IsRegularLocalRing.of_ringEquiv e.symm

private lemma schemeReg (hj : JTwoZ) (X : Scheme.{0}) (g : X ⟶ Spec Z)
    [LocallyOfFiniteType g] : IsOpen (regular X) := by
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  let U := X.affineOpenCover
  let i := U.idx x
  let A := U.X i
  let j : Spec A ⟶ X := U.f i
  obtain ⟨p,hp⟩ : ∃ p, j p = x := U.covers x
  have hfg : LocallyOfFiniteType (j ≫ g) := inferInstance
  obtain ⟨φ,hφ⟩ := Spec.map_surjective (j ≫ g)
  rw [← hφ] at hfg
  have ft : RingHom.FiniteType φ.hom := HasRingHomProperty.Spec_iff.mp hfg
  refine ⟨j '' affineReg A, ?_,j.isOpenEmbedding.isOpenMap _ (hj A φ ft),?_⟩
  · rintro y ⟨q,hq,rfl⟩
    exact (affineAt A X j q).mpr hq
  · exact ⟨p,(affineAt A X j p).mp (by rw [hp]; exact hx),hp⟩

end ModularRegular
open ModularRegular

theorem OMA.solution : type_of% @OMA.S_mo_328156_c2.main := by
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,?_⟩
  · intro h A i hi
    have := finiteTypeNoeth A i hi
    exact ⟨(h A i hi).stableUnderGeneralization,
      (NoetherianSpace.isCompact _).isConstructible (h A i hi)⟩
  · intro h A i hi
    exact PrimeSpectrum.isOpen_of_stableUnderGeneralization_of_isConstructible
      (h A i hi).1 (h A i hi).2
  · intro h A i hi
    exact ⟨(h A i hi).stableUnderGeneralization, fun p hp =>
      ⟨affineReg A, h A i hi, hp, fun _ hq _ => hq⟩⟩
  · intro h A i hi
    have := finiteTypeNoeth A i hi
    exact spreadOpen A (h A i hi).1 (h A i hi).2
  · intro h X Y f g hf hg
    exact schemeReg h X (f ≫ g)
  · intro h A i hi
    have hg : LocallyOfFiniteType (Spec.map i) := HasRingHomProperty.Spec_iff.mpr hi
    have hopen := h (Spec A) (Spec A) (𝟙 _) (Spec.map i) inferInstance hg
    have eq : affineReg A = (𝟙 (Spec A) : Spec A ⟶ Spec A) ⁻¹' regular (Spec A) := by
      ext p
      exact (affineAt A (Spec A) (𝟙 _) p).symm
    rw [eq]
    exact hopen.preimage (Scheme.Hom.continuous _)
  · intro h X Y f g hf hg hl
    intro V
    have ho : IsOpen V := hl.inter (schemeReg h X (f ≫ g))
    have hv : IsOpen (allFiber f V) := by
      have he : allFiber f V = (f '' Vᶜ)ᶜ := by
        ext y
        simp [allFiber,Set.mem_image]
        exact ⟨fun h x hx e => hx (h x e), fun h x e => Classical.byContradiction fun hx => h x hx e⟩
      rw [he]
      exact (f.isClosedMap _ ho.isClosed_compl).isOpen_compl
    refine ⟨ho,hv,⟨hv,?_⟩,?_⟩
    · intro x hx
      exact hx x rfl
    · rintro U ⟨_,hu⟩ y hy x he
      exact hu (show f x ∈ U by rw [he]; exact hy)
