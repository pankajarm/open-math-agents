import OMAStatements.S_mo_321785_c2
import Mathlib

namespace Y1_321785
open CategoryTheory Limits Pretriangulated Triangulated

section heart
variable {C : Type 1} [Category.{0} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] (t : TStructure C)
  {A : Type 1} [Category.{0} A] [Preadditive A] [t.Heart A]

lemma neg ⦃X Y : A⦄ ⦃n : ℤ⦄ (f : t.ιHeart.obj X ⟶ (t.ιHeart.obj Y)⟦n⟧) (hn : n < 0) : f = 0 := by
  have := t.isGE_shift (t.ιHeart.obj Y) 0 n (-n)
  exact t.zero f 0 (-n)

lemma ext_le (T : Triangle C) (hT : T ∈ distTriang C) (n : ℤ) (h1 : t.IsLE T.obj₁ n) (h3 : t.IsLE T.obj₃ n) :
    t.IsLE T.obj₂ n := t.isLE₂ T hT n h1 h3
lemma ext_ge (T : Triangle C) (hT : T ∈ distTriang C) (n : ℤ) (h1 : t.IsGE T.obj₁ n) (h3 : t.IsGE T.obj₃ n) :
    t.IsGE T.obj₂ n := t.isGE₂ T hT n h1 h3

lemma adm : AbelianSubcategory.admissibleMorphism (t.ιHeart (H := A)) = ⊤ := by
  ext X₁ X₂ f
  simp only [MorphismProperty.top_apply, iff_true]
  intro X₃ f₂ f₃ hT
  have a1 : t.IsLE ((t.ιHeart.obj X₁)⟦(1 : ℤ)⟧) (-1) := t.isLE_shift _ 0 1 (-1)
  have a2 : t.IsGE ((t.ιHeart.obj X₁)⟦(1 : ℤ)⟧) (-1) := t.isGE_shift _ 0 1 (-1)
  have b1 : t.IsLE X₃ 0 := ext_le t _ (rot_of_distTriang _ hT) 0 (inferInstanceAs (t.IsLE (t.ιHeart.obj X₂) 0))
    (t.isLE_of_le ((t.ιHeart.obj X₁)⟦(1 : ℤ)⟧) (-1) 0)
  have b2 : t.IsGE X₃ (-1) := ext_ge t _ (rot_of_distTriang _ hT) (-1)
    (t.isGE_of_ge (t.ιHeart.obj X₂) (-1) 0) a2
  obtain ⟨L, G, hL, hG, u, v, w, hT'⟩ := t.exists_triangle X₃ (-1) 0 (by norm_num)
  have l1 : t.IsLE L (-1) := ⟨hL⟩
  have g1 : t.IsGE G 0 := ⟨hG⟩
  have l2 : t.IsGE L (-1) := by
    have h := t.isGE_shift G 0 (-1) 1
    exact ext_ge t _ (inv_rot_of_distTriang _ hT') (-1) (t.isGE_of_ge (G⟦(-1 : ℤ)⟧) (-1) 1) b2
  have g2 : t.IsLE G 0 := by
    have h := t.isLE_shift L (-1) 1 (-2)
    exact ext_le t _ (rot_of_distTriang _ hT') 0 b1 (t.isLE_of_le (L⟦(1 : ℤ)⟧) (-2) 0)
  have k1 : t.heart (L⟦(-1 : ℤ)⟧) :=
    (t.mem_heart_iff _).mpr ⟨t.isLE_shift L (-1) (-1) 0, t.isGE_shift L (-1) (-1) 0⟩
  have k2 : t.heart G := (t.mem_heart_iff _).mpr ⟨g2, g1⟩
  rw [← t.essImage_ιHeart A] at k1 k2
  obtain ⟨K, ⟨eK⟩⟩ := k1
  obtain ⟨Q, ⟨eQ⟩⟩ := k2
  let eL : (t.ιHeart.obj K)⟦(1 : ℤ)⟧ ≅ L := (shiftFunctor C (1 : ℤ)).mapIso eK ≪≫ (shiftEquiv C (1 : ℤ)).counitIso.app L
  refine ⟨K, Q, eL.hom ≫ u, v ≫ eQ.inv, eQ.hom ≫ w ≫ (shiftFunctor C (1 : ℤ)).map eL.inv, ?_⟩
  refine isomorphic_distinguished _ hT' _ (Triangle.isoMk _ _ eL (Iso.refl _) eQ ?_ ?_ ?_)
  · exact Category.comp_id _
  · show (v ≫ eQ.inv) ≫ eQ.hom = 𝟙 _ ≫ v
    simp
  · show (eQ.hom ≫ w ≫ (shiftFunctor C (1 : ℤ)).map eL.inv) ≫ (shiftFunctor C (1 : ℤ)).map eL.hom = eQ.hom ≫ w
    rw [Category.assoc, Category.assoc, ← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.comp_id]
end heart

section main
variable {DG D : Type 1} [Category.{0} DG] [Category.{0} D] [Preadditive DG] [Preadditive D]
      [HasZeroObject DG] [HasZeroObject D] [HasShift DG ℤ] [HasShift D ℤ]
      [∀ n : ℤ, (shiftFunctor DG n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive]
      [Pretriangulated DG] [Pretriangulated D]
      (For : DG ⥤ D) [For.CommShift ℤ] [For.IsTriangulated] (tG : TStructure DG) (t : TStructure D)
      {PG P : Type 1} [Category.{0} PG] [Category.{0} P] [Abelian PG] [Abelian P] [tG.Heart PG] [t.Heart P]
      (R : PG ⥤ P) (e : R ⋙ t.ιHeart ≅ tG.ιHeart ⋙ For)

include e in
lemma add : R.Additive := by
  have : (R ⋙ t.ιHeart).Additive := Functor.additive_of_iso e.symm
  exact ⟨fun {X Y f g} => t.ιHeart.map_injective (by
    have := (R ⋙ t.ιHeart).map_add (f := f) (g := g)
    simpa using this)⟩

include For e in
lemma short (S : ShortComplex PG) (hS : S.ShortExact) [R.Additive] : (S.map R).ShortExact := by
  have := hS.epi_g
  obtain ⟨X, i, δ, hT⟩ := AbelianSubcategory.exists_distinguished_triangle_of_epi (neg tG) (adm tG) S.g
  have hk := AbelianSubcategory.isLimitKernelForkOfDistTriang (neg tG) i S.g δ hT
  have w : i ≫ S.g = 0 := tG.ιHeart.map_injective (by
    have := comp_distTriang_mor_zero₁₂ _ hT
    rw [Functor.map_comp, Functor.map_zero]; exact this)
  let S' : ShortComplex PG := ShortComplex.mk i S.g w
  have hT2 := For.map_distinguished _ hT
  have hT3 : Triangle.mk (t.ιHeart.map (R.map i)) (t.ιHeart.map (R.map S.g))
      (e.hom.app S.X₃ ≫ For.map δ ≫ (For.commShiftIso (1 : ℤ)).hom.app _ ≫
        (shiftFunctor D (1 : ℤ)).map (e.inv.app X)) ∈ distTriang D := by
    refine isomorphic_distinguished _ hT2 _ (Triangle.isoMk _ _ (e.app X) (e.app S.X₂) (e.app S.X₃) ?_ ?_ ?_)
    · exact e.hom.naturality i
    · exact e.hom.naturality S.g
    · have h1 : (shiftFunctor D (1 : ℤ)).map (e.inv.app X) ≫ (shiftFunctor D (1 : ℤ)).map (e.hom.app X) = 𝟙 _ := by
        rw [← Functor.map_comp, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id]
      show (e.hom.app S.X₃ ≫ For.map δ ≫ (For.commShiftIso (1 : ℤ)).hom.app _ ≫
        (shiftFunctor D (1 : ℤ)).map (e.inv.app X)) ≫ (shiftFunctor D (1 : ℤ)).map (e.hom.app X) =
          e.hom.app S.X₃ ≫ For.map δ ≫ (For.commShiftIso (1 : ℤ)).hom.app _
      simp only [Category.assoc]
      erw [h1, Category.comp_id]
  have hk' := AbelianSubcategory.isLimitKernelForkOfDistTriang (neg t) (R.map i) (R.map S.g) _ hT3
  have hc' := AbelianSubcategory.isColimitCokernelCoforkOfDistTriang (neg t) (R.map i) (R.map S.g) _ hT3
  have h' : (S'.map R).ShortExact :=
    { exact := (S'.map R).exact_of_f_is_kernel hk'
      mono_f := mono_of_isLimit_fork hk'
      epi_g := epi_of_isColimit_cofork hc' }
  let φ : X ≅ S.X₁ := IsLimit.conePointUniqueUpToIso hk hS.fIsKernel
  have hφ : φ.hom ≫ S.f = i := IsLimit.conePointUniqueUpToIso_hom_comp hk hS.fIsKernel WalkingParallelPair.zero
  let ψ : S' ≅ S := ShortComplex.isoMk φ (Iso.refl _) (Iso.refl _) (by simp [S', hφ]) (by simp [S'])
  exact ShortComplex.shortExact_of_iso (R.mapShortComplex.mapIso ψ) h'

lemma img [R.Additive] [PreservesFiniteLimits R] [PreservesFiniteColimits R] {X Y : PG} (f : X ⟶ Y) {X' Y' : P}
    (f' : X' ⟶ Y') (a : R.obj X ≅ X') (b : R.obj Y ≅ Y') (h : a.hom ≫ f' = R.map f ≫ b.hom) :
    ∃ θ : R.obj (image f) ≅ image f', R.map (factorThruImage f) ≫ θ.hom = a.hom ≫ factorThruImage f' ∧
      θ.hom ≫ image.ι f' = R.map (image.ι f) ≫ b.hom := by
  have comm : (a.inv ≫ R.map (factorThruImage f)) ≫ (R.map (image.ι f) ≫ b.hom) = f' := by
    rw [Category.assoc, ← R.map_comp_assoc, image.fac, ← h, Iso.inv_hom_id_assoc]
  have : StrongEpi (a.inv ≫ R.map (factorThruImage f)) := strongEpi_of_epi _
  have h2 := image.isoStrongEpiMono_hom_comp_ι _ _ comm
  refine ⟨image.isoStrongEpiMono _ _ comm, ?_, h2⟩
  rw [← cancel_mono (image.ι f'), Category.assoc, h2, Category.assoc, image.fac, h, ← R.map_comp_assoc, image.fac]
end main
end Y1_321785

open CategoryTheory Limits Pretriangulated Triangulated in
theorem OMA.solution : type_of% @OMA.S_mo_321785_c2.main := by
  intro DG D _ _ _ _ _ _ _ _ _ _ _ _ For _ _ tG t PG P _ _ _ _ _ _ R e
  have hA := Y1_321785.add For tG t R e
  have hS := fun S hS => Y1_321785.short For tG t R e S hS
  obtain ⟨h1, h2⟩ := ((Functor.exact_tfae R).out 0 3).mp hS
  refine ⟨fun A B f => ⟨inferInstance, inferInstance⟩, ?_⟩
  intro UG U _ _ RU jSh jSt can jSh' jSt' can' a b h M
  exact Y1_321785.img R _ _ (a.app M) (b.app M) (h M)
