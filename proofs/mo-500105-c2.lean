import OMAStatements.S_mo_500105_c2
import Mathlib

namespace P500105
open OMA.S_mo_500105_c2 CategoryTheory MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

variable {V W : Type 1} [Category.{0} V] [Category.{0} W] [MonoidalCategory V]
    [MonoidalCategory W] {F : V ⥤ W} {G : W ⥤ V} [F.Monoidal] [G.LaxMonoidal] (adj : F ⊣ G)

lemma canc {A B : V} {X Z : W} (a : F.obj (A ⊗ B) ⟶ X) (t : X ⟶ Z) :
    a ≫ t = δ F A B ≫ (μ F A B ≫ a) ≫ t := by
  rw [Category.assoc, Functor.Monoidal.δ_μ_assoc]

lemma canc' {A B : V} {Z : W} (t : F.obj A ⊗ F.obj B ⟶ Z) :
    μ F A B ≫ δ F A B ≫ t = t := by
  rw [Functor.Monoidal.μ_δ_assoc]

/-- transpose `A ⟶ G X` to `F A ⟶ X` -/
def fl {A : V} {X : W} (a : A ⟶ G.obj X) : F.obj A ⟶ X := F.map a ≫ adj.counit.app X

lemma fl_inj {A : V} {X : W} {a b : A ⟶ G.obj X} (h : fl adj a = fl adj b) : a = b := by
  have := congrArg (adj.homEquiv A X) h
  simpa [fl, Adjunction.homEquiv_unit] using this

lemma fl_pre {A B : V} {X : W} (c : B ⟶ A) (a : A ⟶ G.obj X) :
    fl adj (c ≫ a) = F.map c ≫ fl adj a := by simp [fl]

lemma fl_homEquiv {A : V} {X : W} (g : F.obj A ⟶ X) : fl adj (adj.homEquiv A X g) = g := by
  simp [fl, Adjunction.homEquiv_unit]

variable [adj.IsMonoidal]

lemma fl_mul {A B : V} {X Y Z : W} (a : A ⟶ G.obj X) (b : B ⟶ G.obj Y) (c : X ⊗ Y ⟶ Z) :
    fl adj ((a ⊗ₘ b) ≫ μ G X Y ≫ G.map c) = δ F A B ≫ (fl adj a ⊗ₘ fl adj b) ≫ c := by
  simp only [fl, Functor.map_comp, Category.assoc, Adjunction.counit_naturality]
  rw [Adjunction.map_μ_comp_counit_app_tensor_assoc, ← δ_natural_assoc,
    ← tensorHom_comp_tensorHom_assoc]

lemma fl_unit {Z : W} (e : 𝟙_ W ⟶ Z) : ε F ≫ fl adj (ε G ≫ G.map e) = e := by
  simp only [fl, Functor.map_comp, Category.assoc, Adjunction.counit_naturality]
  rw [Adjunction.map_ε_comp_counit_app_unit_assoc, Functor.Monoidal.ε_η_assoc]

variable {C : Type 1} [EnrichedCategory W C]

lemma fl_comp {A B : V} {X Y Z : TransportEnrichment G C} (a : A ⟶ (X ⟶[V] Y)) (b : B ⟶ (Y ⟶[V] Z)) :
    fl adj (X := EnrichedCategory.Hom (V := W) (C := C) X Z) ((a ⊗ₘ b) ≫ eComp V X Y Z) =
      δ F A B ≫ (fl adj (X := EnrichedCategory.Hom (V := W) (C := C) X Y) a ⊗ₘ
        fl adj (X := EnrichedCategory.Hom (V := W) (C := C) Y Z) b) ≫ eComp (C := C) W X Y Z :=
  fl_mul adj a b _

variable {J : Type} [EnrichedCategory V J]

/-- the weight `F Φ` -/
def FW (F : V ⥤ W) [F.Monoidal] (Φ : Weight V J) : Weight W (TransportEnrichment F J) where
  obj j := F.obj (Φ.obj j)
  act i j := μ F _ _ ≫ F.map (Φ.act i j)
  id_act := fun (i : J) => by
    change ((ε F ≫ F.map (eId V (C := J) i)) ▷ _) ≫ μ F _ _ ≫ F.map (Φ.act i i) = _
    rw [comp_whiskerRight, Category.assoc, μ_natural_left_assoc, ← F.map_comp, Φ.id_act,
      ← Functor.LaxMonoidal.left_unitality]
  comp_act := fun (i j k : J) => by
    change ((μ F _ _ ≫ F.map (eComp V (C := J) i j k)) ▷ _) ≫ μ F _ _ ≫ F.map (Φ.act i k) =
      (α_ _ _ _).hom ≫ (F.obj (EnrichedCategory.Hom (V := V) (C := J) i j) ◁
        (μ F _ _ ≫ F.map (Φ.act j k))) ≫ μ F _ _ ≫ F.map (Φ.act i j)
    rw [comp_whiskerRight, Category.assoc, μ_natural_left_assoc, ← F.map_comp, Φ.comp_act,
      MonoidalCategory.whiskerLeft_comp, Category.assoc, μ_natural_right_assoc, F.map_comp,
      F.map_comp, Functor.LaxMonoidal.associativity_assoc]

/-- the transposed diagram -/
def FD (D : EnrichedFunctor V J (TransportEnrichment G C)) :
    EnrichedFunctor W (TransportEnrichment F J) C where
  obj j := D.obj j
  map i j := fl adj (X := EnrichedCategory.Hom (V := W) (C := C) (D.obj i) (D.obj j)) (D.map i j)
  map_id := fun (i : J) => by
    change (ε F ≫ F.map (eId V (C := J) i)) ≫ fl adj _ = _
    rw [Category.assoc, ← fl_pre, D.map_id]
    exact fl_unit adj (eId W (C := C) (D.obj i))
  map_comp := fun (i j k : J) => by
    change (μ F _ _ ≫ F.map (eComp V (C := J) i j k)) ≫ fl adj _ = _
    rw [Category.assoc, ← fl_pre, D.map_comp, fl_comp, Functor.Monoidal.μ_δ_assoc]

end P500105

open P500105 OMA.S_mo_500105_c2 CategoryTheory MonoidalCategory Functor.LaxMonoidal
  Functor.OplaxMonoidal in
theorem OMA.solution : type_of% @OMA.S_mo_500105_c2.main := by
  intro V W _ _ _ _ F G _ _ adj _ C _ hC J _ Φ D
  obtain ⟨p, θ, h1, h2⟩ := hC (TransportEnrichment F J) (FW F Φ) (FD adj D)
  let H : C → C → W := fun a b => EnrichedCategory.Hom (V := W) (C := C) a b
  obtain ⟨η, hη⟩ : ∃ η : ∀ j, Φ.obj j ⟶ G.obj (H (D.obj j) p),
      ∀ j, fl adj (X := H (D.obj j) p) (η j) = θ j :=
    ⟨fun j => adj.homEquiv (Φ.obj j) (H (D.obj j) p) (θ j), fun j => fl_homEquiv adj _⟩
  refine ⟨p, η, fun i j => ?_, ?_⟩
  · apply fl_inj adj (X := H (D.obj i) p)
    refine (fl_pre adj _ _).trans ?_
    refine Eq.trans ?_ (fl_comp adj _ _).symm
    rw [hη, hη]
    have := congrArg (fun t => δ F _ _ ≫ t) (h1 i j)
    refine Eq.trans ?_ this
    exact canc (F := F) (F.map (Φ.act i j)) (θ i)
  · intro u d x hx
    have hy : IsNatural (FW F Φ) (FD adj D) (F.obj u) d
        (fun j => μ F _ _ ≫ fl adj (X := H (D.obj j) d) (x j)) := by
      intro i j
      have := congrArg (fl adj (X := H (D.obj i) d)) (hx i j)
      rw [fl_pre] at this
      replace this := this.trans ((fl_pre adj _ _).trans (congrArg (fun t => F.map _ ≫ t) (fl_comp adj _ _)))
      change ((μ F _ _ ≫ F.map (Φ.act i j)) ▷ F.obj u) ≫ μ F _ _ ≫ _ = (α_ _ _ _).hom ≫
        (fl adj (X := H (D.obj i) (D.obj j)) (D.map i j) ⊗ₘ (μ F _ _ ≫ fl adj (X := H (D.obj j) d) (x j))) ≫
          eComp (C := C) W (D.obj i) (D.obj j) d
      rw [comp_whiskerRight, Category.assoc, μ_natural_left_assoc, this,
        Functor.LaxMonoidal.associativity_assoc, Functor.Monoidal.μ_δ_assoc]
      conv_rhs => rw [← Category.id_comp (fl adj (X := H (D.obj i) (D.obj j)) (D.map i j)),
        ← tensorHom_comp_tensorHom, id_tensorHom]
      simp only [Category.assoc]
    obtain ⟨f, hf, hu⟩ := h2 (F.obj u) d _ hy
    refine ⟨adj.homEquiv u (H p d) f, fun j => ?_, fun g hg => ?_⟩
    · apply fl_inj adj (X := H (D.obj j) d)
      refine Eq.trans ?_ (fl_comp adj _ _).symm
      rw [hη, fl_homEquiv]
      refine Eq.trans ?_ (congrArg (fun t => δ F _ _ ≫ t) (hf j))
      change _ = δ F _ _ ≫ μ F _ _ ≫ _
      rw [Functor.Monoidal.δ_μ_assoc]
    · apply fl_inj adj (X := H p d)
      rw [fl_homEquiv]
      refine hu _ fun (j : J) => ?_
      have := congrArg (fl adj (X := H (D.obj j) d)) (hg j)
      replace this := this.trans (fl_comp adj _ _)
      rw [hη] at this
      change μ F _ _ ≫ _ = _
      rw [this]
      exact canc' (F := F) (A := Φ.obj j) (B := u) ((θ j ⊗ₘ fl adj (X := H p d) g) ≫
        eComp (C := C) W (D.obj j) p d)
