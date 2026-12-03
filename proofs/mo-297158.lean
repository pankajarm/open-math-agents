import OMAStatements.S_mo_297158
import Mathlib

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry in
theorem OMA.S297_fwd {Y : Scheme.{u}} [IsAffine Y] (I : Type u) [SmallCategory I]
    (R : I ⥤ CommRingCat.{u}) (g : ∀ i, Spec (R.obj i) ⟶ Y)
    (hg : ∀ (i j : I) (φ : i ⟶ j), Spec.map (R.map φ) ≫ g i = g j) :
    ∃! h : Spec (limit R) ⟶ Y, ∀ i, Spec.map (limit.π R i) ≫ h = g i := by
  let f : ∀ i, Γ(Y, ⊤) ⟶ R.obj i := fun i => Spec.preimage (g i ≫ Y.isoSpec.hom)
  have hf : ∀ i, Spec.map (f i) = g i ≫ Y.isoSpec.hom := fun i => Spec.map_preimage _
  have hnat : ∀ (i j : I) (φ : i ⟶ j), 𝟙 Γ(Y, ⊤) ≫ f j = f i ≫ R.map φ := by
    intro i j φ
    apply Spec.map_injective
    rw [Category.id_comp, Spec.map_comp, hf, hf, ← Category.assoc, hg]
  let c : Cone R := { pt := Γ(Y, ⊤), π := { app := f, naturality := hnat } }
  refine ⟨Spec.map (limit.lift R c) ≫ Y.isoSpec.inv, ?_, ?_⟩
  · intro i
    rw [← Category.assoc, ← Spec.map_comp, limit.lift_π]
    change Spec.map (f i) ≫ _ = _
    rw [hf, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  · intro h' hh'
    have hu : Spec.preimage (h' ≫ Y.isoSpec.hom) = limit.lift R c := by
      apply limit.hom_ext
      intro i
      rw [limit.lift_π]
      apply Spec.map_injective
      change _ = Spec.map (f i)
      rw [Spec.map_comp, Spec.map_preimage, hf, ← hh' i, Category.assoc]
    rw [← hu, Spec.map_preimage, Category.assoc, Iso.hom_inv_id, Category.comp_id]

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry in
theorem OMA.solution : type_of% @OMA.S_mo_297158.main := by
  intro X
  constructor
  · intro hX I _ R g hg
    exact OMA.S297_fwd I R g hg
  · intro H
    let R : X.AffineZariskiSiteᵒᵖ ⥤ CommRingCat :=
      (Scheme.AffineZariskiSite.toOpensFunctor X).op ⋙ X.presheaf
    obtain ⟨h, hh, -⟩ := H X.AffineZariskiSiteᵒᵖ R (fun U => U.unop.2.fromSpec)
      (by intro i j φ; exact i.unop.2.map_fromSpec j.unop.2 _)
    let s : Cocone (Scheme.AffineZariskiSite.toOpensFunctor X ⋙ X.presheaf.rightOp ⋙ Scheme.Spec) :=
      { pt := Spec (limit R)
        ι := { app := fun U => Spec.map (limit.π R (Opposite.op U))
               naturality := by
                 intro U V f
                 change Spec.map (R.map f.op) ≫ Spec.map (limit.π R (Opposite.op V)) =
                   Spec.map (limit.π R (Opposite.op U)) ≫ 𝟙 _
                 rw [← Spec.map_comp, limit.w, Category.comp_id] } }
    obtain ⟨glued, hfac⟩ : ∃ glued : X ⟶ Spec (limit R), ∀ U : X.AffineZariskiSite,
        U.2.fromSpec ≫ glued = Spec.map (limit.π R (Opposite.op U)) :=
      ⟨(Scheme.AffineZariskiSite.isColimitCocone X).desc s,
        fun U => (Scheme.AffineZariskiSite.isColimitCocone X).fac s U⟩
    have key : ∀ U : X.AffineZariskiSite, U.2.fromSpec ≫ glued ≫ h = U.2.fromSpec := by
      intro U
      rw [← Category.assoc, hfac]
      exact hh (Opposite.op U)
    have h1 : glued ≫ h = 𝟙 X := by
      apply (Scheme.AffineZariskiSite.isColimitCocone X).hom_ext
      intro U
      exact (key U).trans (Category.comp_id _).symm
    have h2 : h ≫ glued = 𝟙 _ := by
      have hu : Spec.preimage (h ≫ glued) = 𝟙 _ := by
        apply limit.hom_ext
        intro i
        rw [Category.id_comp]
        apply Spec.map_injective
        rw [Spec.map_comp, Spec.map_preimage, ← Category.assoc, hh i]
        exact hfac i.unop
      rw [← Spec.map_preimage (h ≫ glued), hu, Spec.map_id]
    have : IsIso glued := ⟨⟨h, h1, h2⟩⟩
    exact IsAffine.of_isIso glued

