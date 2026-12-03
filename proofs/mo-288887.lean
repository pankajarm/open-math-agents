import OMAStatements.S_mo_288887
import Mathlib

namespace OMA.W266
open CategoryTheory
open CategoryTheory.Localization.Construction (LocQuiver ιPaths ψ₁ ψ₂)
open OMA.S_mo_288887

universe u v w x

variable {C : Type u} [Category.{v} C]

def liftQ (W : MorphismProperty C) (left : Bool) {D : Type w} [Category.{x} D] (F : C ⥤ D)
    (r : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), W f → (F.obj Y ⟶ F.obj X))
    (hr : ∀ ⦃X Y : C⦄ (f : X ⟶ Y) (hf : W f), Law left (F.map f) (r f hf)) :
    Adjoin W left ⥤ D :=
  CategoryTheory.Quotient.lift (Relations W left)
    (Paths.lift
      { obj := fun X => F.obj X.obj
        map := by
          intro X Y
          rintro (f | ⟨g, hg⟩)
          · exact F.map f
          · exact r g hg })
    (by
      intro X Y f₁ f₂ rr
      rcases rr with _ | _ | ⟨f, hf, rfl⟩ | ⟨f, hf, rfl⟩
      · rw [CategoryTheory.Functor.map_id]
        erw [Paths.lift_toPath]
        exact F.map_id _
      · rw [CategoryTheory.Functor.map_comp]
        erw [Paths.lift_toPath, Paths.lift_toPath, Paths.lift_toPath]
        exact F.map_comp _ _
      · have := hr f hf
        simp only [Law, if_true] at this
        rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id]
        erw [Paths.lift_toPath, Paths.lift_toPath]
        exact this
      · have := hr f hf
        simp only [Law, Bool.false_eq_true, if_false] at this
        rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id]
        erw [Paths.lift_toPath, Paths.lift_toPath]
        exact this)

theorem liftQ_fac (W : MorphismProperty C) (left : Bool) {D : Type w} [Category.{x} D]
    (F : C ⥤ D)
    (r : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), W f → (F.obj Y ⟶ F.obj X))
    (hr : ∀ ⦃X Y : C⦄ (f : X ⟶ Y) (hf : W f), Law left (F.map f) (r f hf)) :
    incl W left ⋙ liftQ W left F r hr = F :=
  CategoryTheory.Functor.ext (fun _ => rfl)
    (by
      intro X Y f
      have hm : (liftQ W left F r hr).map ((incl W left).map f) = F.map f := by
        erw [CategoryTheory.Quotient.lift_map_functor_map, Paths.lift_toPath]
        rfl
      rw [CategoryTheory.Functor.comp_map, hm]
      exact (by simp : F.map f = 𝟙 (F.obj X) ≫ F.map f ≫ 𝟙 (F.obj Y)))

theorem liftQ_rev (W : MorphismProperty C) (left : Bool) {D : Type w} [Category.{x} D]
    (F : C ⥤ D)
    (r : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), W f → (F.obj Y ⟶ F.obj X))
    (hr : ∀ ⦃X Y : C⦄ (f : X ⟶ Y) (hf : W f), Law left (F.map f) (r f hf))
    {X Y : C} (f : X ⟶ Y) (hf : W f) :
    (liftQ W left F r hr).map (reverse W left f hf) = r f hf := by
  erw [CategoryTheory.Quotient.lift_map_functor_map, Paths.lift_toPath]
  rfl

theorem uniqQ (W : MorphismProperty C) (left : Bool) {D : Type w} [Category.{x} D]
    (G₁ G₂ : Adjoin W left ⥤ D) (h : incl W left ⋙ G₁ = incl W left ⋙ G₂)
    (hr : ∀ ⦃X Y : C⦄ (f : X ⟶ Y) (hf : W f),
      G₁.map (reverse W left f hf) = eqToHom (CategoryTheory.Functor.congr_obj h Y) ≫
        G₂.map (reverse W left f hf) ≫ eqToHom (CategoryTheory.Functor.congr_obj h X).symm) :
    G₁ = G₂ := by
  suffices h' : CategoryTheory.Quotient.functor _ ⋙ G₁ = CategoryTheory.Quotient.functor _ ⋙ G₂ by
    refine CategoryTheory.Functor.ext ?_ ?_
    · rintro ⟨⟨X⟩⟩
      exact CategoryTheory.Functor.congr_obj h X
    · rintro ⟨⟨X⟩⟩ ⟨⟨Y⟩⟩ ⟨f⟩
      exact CategoryTheory.Functor.congr_hom h' f
  refine Paths.ext_functor ?_ ?_
  · funext X
    cases X
    exact CategoryTheory.Functor.congr_obj h _
  · rintro ⟨X⟩ ⟨Y⟩ (f | ⟨w, hw⟩)
    · exact CategoryTheory.Functor.congr_hom h f
    · exact hr w hw

theorem liftQ_map_incl (W : MorphismProperty C) (left : Bool) {D : Type w} [Category.{x} D]
    (F : C ⥤ D)
    (r : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), W f → (F.obj Y ⟶ F.obj X))
    (hr : ∀ ⦃X Y : C⦄ (f : X ⟶ Y) (hf : W f), Law left (F.map f) (r f hf))
    {X Y : C} (f : X ⟶ Y) :
    (liftQ W left F r hr).map ((incl W left).map f) = F.map f := by
  erw [CategoryTheory.Quotient.lift_map_functor_map, Paths.lift_toPath]
  rfl

theorem eqh {D : Type w} [Category.{x} D] {X Y : D} (p : X = X) (q : Y = Y) (g : X ⟶ Y) :
    eqToHom p ≫ g ≫ eqToHom q = g := by simp

theorem law_incl (W : MorphismProperty C) (left : Bool) {X Y : C} (f : X ⟶ Y) (hf : W f) :
    Law left ((incl W left).map f) (reverse W left f hf) := by
  cases left
  · simp only [Law, Bool.false_eq_true, if_false]
    change (CategoryTheory.Quotient.functor (Relations W false)).map (ψ₂ W f hf) ≫
      (CategoryTheory.Quotient.functor (Relations W false)).map (ψ₁ W f) = 𝟙 _
    rw [← CategoryTheory.Functor.map_comp]
    rw [CategoryTheory.Quotient.sound _ (Relations.rightInv f hf rfl)]
    exact CategoryTheory.Functor.map_id _ _
  · simp only [Law, if_true]
    change (CategoryTheory.Quotient.functor (Relations W true)).map (ψ₁ W f) ≫
      (CategoryTheory.Quotient.functor (Relations W true)).map (ψ₂ W f hf) = 𝟙 _
    rw [← CategoryTheory.Functor.map_comp]
    rw [CategoryTheory.Quotient.sound _ (Relations.leftInv f hf rfl)]
    exact CategoryTheory.Functor.map_id _ _

theorem law_map {A : Type w} [Category.{x} A] {B : Type*} [Category B] (G : A ⥤ B) (b : Bool)
    {X Y : A} (a : X ⟶ Y) (g : Y ⟶ X) (h : Law b a g) : Law b (G.map a) (G.map g) := by
  cases b
  · simp only [Law, Bool.false_eq_true, if_false] at h ⊢
    rw [← CategoryTheory.Functor.map_comp, h, CategoryTheory.Functor.map_id]
  · simp only [Law, if_true] at h ⊢
    rw [← CategoryTheory.Functor.map_comp, h, CategoryTheory.Functor.map_id]

theorem isIso_of_laws {A : Type w} [Category.{x} A] (b : Bool) {X Y : A} (a : X ⟶ Y)
    (g h : Y ⟶ X) (hg : Law b a g) (hh : Law (!b) a h) : IsIso a := by
  cases b
  · simp only [Law, Bool.false_eq_true, if_false, Bool.not_false, if_true] at hg hh
    have : g = h := by
      calc g = g ≫ (a ≫ h) := by rw [hh, Category.comp_id]
        _ = (g ≫ a) ≫ h := (Category.assoc _ _ _).symm
        _ = h := by rw [hg, Category.id_comp]
    subst this
    exact ⟨⟨g, hh, hg⟩⟩
  · simp only [Law, if_true, Bool.not_true, Bool.false_eq_true, if_false] at hg hh
    have : g = h := by
      calc g = (h ≫ a) ≫ g := by rw [hh, Category.id_comp]
        _ = h ≫ (a ≫ g) := Category.assoc _ _ _
        _ = h := by rw [hg, Category.comp_id]
    subst this
    exact ⟨⟨g, hg, hh⟩⟩

theorem eq_of_law {A : Type w} [Category.{x} A] (b : Bool) {X Y : A} (a : X ⟶ Y) [IsIso a]
    (x y : Y ⟶ X) (hx : a ≫ x = 𝟙 X) (hy : Law b a y) : x = y := by
  have e1 : x = inv a := IsIso.eq_inv_of_hom_inv_id hx
  cases b
  · simp only [Law, Bool.false_eq_true, if_false] at hy
    rw [e1, IsIso.eq_inv_of_inv_hom_id hy]
  · simp only [Law, if_true] at hy
    rw [e1, IsIso.eq_inv_of_hom_inv_id hy]

theorem aux.{a, b, c, d} : type_of% @OMA.S_mo_288887.main.{a, b, c, d} := by
  intro C _ W left
  refine ⟨fun X Y f hf => law_incl W left f hf, ?_, ?_⟩
  · intro D _ F r hr
    refine ⟨liftQ W left F r hr, ⟨liftQ_fac W left F r hr, fun X Y f hf => ?_⟩, ?_⟩
    · rw [liftQ_rev]
      exact (eqh _ _ _).symm
    · rintro G ⟨h, hG⟩
      apply uniqQ W left G _ (h.trans (liftQ_fac W left F r hr).symm)
      intro X Y f hf
      rw [hG f hf, liftQ_rev]
      rfl
  · let L1 := incl W left
    let W' := W.strictMap L1
    let L2 := incl W' (!left)
    have hlaw1 : ∀ ⦃X Y : C⦄ (f : X ⟶ Y) (hf : W f),
        Law left (W.Q.map f) (Localization.Construction.wInv f hf) := by
      intro X Y f hf
      cases left
      · simp only [Law, Bool.false_eq_true, if_false]
        exact (Localization.Construction.wIso f hf).inv_hom_id
      · simp only [Law, if_true]
        exact (Localization.Construction.wIso f hf).hom_inv_id
    let F1 := liftQ W left W.Q (fun X Y f hf => Localization.Construction.wInv f hf) hlaw1
    have hiso1 : ∀ ⦃A B : Adjoin W left⦄ (g : A ⟶ B), W' g → IsIso (F1.map g) := by
      intro A B g hg
      cases hg with
      | map hf =>
        rw [liftQ_map_incl]
        exact MorphismProperty.Q_inverts W _ hf
    let r2 : ∀ ⦃A B : Adjoin W left⦄ (g : A ⟶ B), W' g → (F1.obj B ⟶ F1.obj A) :=
      fun A B g hg => @inv _ _ _ _ (F1.map g) (hiso1 g hg)
    have hlaw2 : ∀ ⦃A B : Adjoin W left⦄ (g : A ⟶ B) (hg : W' g),
        Law (!left) (F1.map g) (r2 g hg) := by
      intro A B g hg
      have := hiso1 g hg
      cases left
      · simp only [Law, Bool.not_false, if_true]
        exact IsIso.hom_inv_id _
      · simp only [Law, Bool.not_true, Bool.false_eq_true, if_false]
        exact IsIso.inv_hom_id _
    let FF : Twice W left ⥤ W.Localization := liftQ W' (!left) F1 r2 hlaw2
    have hinv : W.IsInvertedBy (inclTwice W left) := by
      intro X Y f hf
      have hW' : W' (L1.map f) := MorphismProperty.map_mem_strictMap _ _ f hf
      exact isIso_of_laws left _ _ _ (law_map L2 left _ _ (law_incl W left f hf))
        (law_incl W' (!left) (L1.map f) hW')
    let GG := Localization.Construction.lift (inclTwice W left) hinv
    have e1 : inclTwice W left ⋙ FF = W.Q := by
      change (L1 ⋙ L2) ⋙ FF = W.Q
      rw [CategoryTheory.Functor.assoc, liftQ_fac, liftQ_fac]
    have e2 : W.Q ⋙ GG = inclTwice W left := Localization.Construction.fac _ _
    have hF1GG : F1 ⋙ GG = L2 := by
      have h1 : incl W left ⋙ F1 ⋙ GG = incl W left ⋙ L2 := by
        rw [← CategoryTheory.Functor.assoc, liftQ_fac, e2]
        rfl
      refine uniqQ W left _ _ h1 ?_
      · intro X Y f hf
        refine (?_ : _ = L2.map (reverse W left f hf)).trans (eqh _ _ _).symm
        rw [CategoryTheory.Functor.comp_map, liftQ_rev]
        have : IsIso (L2.map (L1.map f)) := hinv f hf
        refine eq_of_law left (L2.map (L1.map f)) _ _ ?_
          (law_map L2 left _ _ (law_incl W left f hf))
        have hk : GG.map (W.Q.map f) = L2.map (L1.map f) := by
          have := CategoryTheory.Functor.congr_hom e2 f
          rw [CategoryTheory.Functor.comp_map] at this
          rw [this]
          exact eqh _ _ _
        rw [← hk]
        refine Eq.trans (CategoryTheory.Functor.map_comp GG _ _).symm ?_
        erw [(Localization.Construction.wIso f hf).hom_inv_id]
        exact CategoryTheory.Functor.map_id _ _
    have e3 : FF ⋙ GG = 𝟭 _ := by
      have h2 : incl W' (!left) ⋙ FF ⋙ GG = incl W' (!left) ⋙ 𝟭 _ := by
        rw [← CategoryTheory.Functor.assoc, liftQ_fac, hF1GG]
        exact (CategoryTheory.Functor.comp_id L2).symm
      refine uniqQ W' (!left) _ _ h2 ?_
      · intro A B g hg
        refine (?_ : _ = (𝟭 _).map (reverse W' (!left) g hg)).trans (eqh _ _ _).symm
        cases hg with
        | @map X Y f hf =>
          rw [CategoryTheory.Functor.comp_map, liftQ_rev, CategoryTheory.Functor.id_map]
          have : IsIso (L2.map (L1.map f)) := hinv f hf
          refine eq_of_law (!left) (L2.map (L1.map f)) _ _ ?_ (law_incl W' (!left) _ _)
          have hk : GG.map (F1.map (L1.map f)) = L2.map (L1.map f) := by
            have := CategoryTheory.Functor.congr_hom hF1GG (L1.map f)
            rw [CategoryTheory.Functor.comp_map] at this
            rw [this]
            exact eqh _ _ _
          rw [← hk]
          refine Eq.trans (CategoryTheory.Functor.map_comp GG _ _).symm ?_
          have := hiso1 _ (MorphismProperty.map_mem_strictMap _ _ _ hf)
          erw [IsIso.hom_inv_id]
          exact CategoryTheory.Functor.map_id _ _
    have e4 : GG ⋙ FF = 𝟭 _ := by
      apply Localization.Construction.uniq
      rw [← CategoryTheory.Functor.assoc, e2, e1]
      exact (CategoryTheory.Functor.comp_id _).symm
    exact ⟨FF, GG, e1, e2, e3, e4⟩

end OMA.W266

theorem OMA.solution : type_of% @OMA.S_mo_288887.main := OMA.W266.aux
