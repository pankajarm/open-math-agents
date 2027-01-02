import OMAStatements.S_mo_198037_c2
import Mathlib

namespace OMA.P_mo_198037_c2

open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra
open OMA.S_mo_198037_c2

universe v u

/-- indiscrete category on `A` -/
structure Ind (A : Type u) : Type u where
  a : A

instance (A : Type u) : Category.{v} (Ind A) where
  Hom _ _ := PUnit.{v + 1}
  id _ := PUnit.unit
  comp _ _ := PUnit.unit

instance (A : Type u) (x y : Ind A) : Subsingleton (x ⟶ y) :=
  inferInstanceAs (Subsingleton PUnit)

def arr {A : Type u} (x y : Ind A) : x ⟶ y := PUnit.unit

instance (A : Type u) [Nonempty A] : HasFiniteLimits (Ind.{u} A) where
  out _ _ _ := ⟨fun _ => ⟨⟨⟨⟨⟨Classical.arbitrary A⟩, ⟨fun _ => arr _ _, fun _ _ _ => Subsingleton.elim _ _⟩⟩,
    ⟨fun _ => arr _ _, fun _ _ => Subsingleton.elim _ _, fun _ _ _ => Subsingleton.elim _ _⟩⟩⟩⟩⟩

instance (A : Type u) [Nonempty A] : HasFiniteColimits (Ind.{u} A) where
  out _ _ _ := ⟨fun _ => ⟨⟨⟨⟨⟨Classical.arbitrary A⟩, ⟨fun _ => arr _ _, fun _ _ _ => Subsingleton.elim _ _⟩⟩,
    ⟨fun _ => arr _ _, fun _ _ => Subsingleton.elim _ _, fun _ _ _ => Subsingleton.elim _ _⟩⟩⟩⟩⟩

instance (A : Type u) : CategoryWithFibrations (Ind A) := ⟨⊤⟩
instance (A : Type u) : CategoryWithCofibrations (Ind A) := ⟨⊤⟩
instance (A : Type u) : CategoryWithWeakEquivalences (Ind A) := ⟨⊤⟩

lemma we {A : Type u} {a b : Ind.{u} A} (f : a ⟶ b) : weakEquivalences (Ind A) f :=
  MorphismProperty.top_apply f
lemma co {A : Type u} {a b : Ind.{u} A} (f : a ⟶ b) : cofibrations (Ind A) f :=
  MorphismProperty.top_apply f
lemma fi {A : Type u} {a b : Ind.{u} A} (f : a ⟶ b) : fibrations (Ind A) f :=
  MorphismProperty.top_apply f

lemma lft {A : Type u} {a b x y : Ind A} (i : a ⟶ b) (p : x ⟶ y) : HasLiftingProperty i p :=
  ⟨fun _ => ⟨⟨⟨arr _ _, Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩⟩⟩

instance (A : Type u) [Nonempty A] : ModelCategory.{v} (Ind A) where
  cm2 := { comp_mem := fun _ _ _ _ => we _
           of_postcomp := fun _ _ _ _ => we _
           of_precomp := fun _ _ _ _ => we _ }
  cm3a := ⟨fun _ _ => we _⟩
  cm3b := ⟨fun _ _ => fi _⟩
  cm3c := ⟨fun _ _ => co _⟩
  cm4a i p _ _ _ := lft i p
  cm4b i p _ _ _ := lft i p
  cm5a := ⟨fun {X Y} f => ⟨{ Z := Y, i := f, p := 𝟙 _, hi := ⟨co _, we _⟩, hp := fi _ }⟩⟩
  cm5b := ⟨fun {X Y} f => ⟨{ Z := Y, i := f, p := 𝟙 _, hi := co _, hp := ⟨fi _, we _⟩ }⟩⟩

def mc (A : Type u) [Nonempty A] : ModelCat.{v, u} := ⟨Ind A⟩

def pt {A : Type u} (a : A) : Ind PUnit.{u + 1} ⥤ Ind A where
  obj _ := ⟨a⟩
  map _ := arr _ _

def toPt (A : Type u) : Ind A ⥤ Ind PUnit.{u + 1} where
  obj _ := ⟨PUnit.unit⟩
  map _ := arr _ _

def ptAdj {A : Type u} (a : A) : pt.{u, v} a ⊣ toPt.{u, v} A :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun _ _ => ⟨fun _ => arr _ _, fun _ => arr _ _, fun _ => Subsingleton.elim _ _,
        fun _ => Subsingleton.elim _ _⟩
      homEquiv_naturality_left_symm := fun _ _ => Subsingleton.elim _ _
      homEquiv_naturality_right := fun _ _ => Subsingleton.elim _ _ }

def ptHom {A : Type u} [Nonempty A] (a : A) : mc.{v, u} PUnit.{u + 1} ⟶ mc A :=
  ⟨pt a, ⟨_, ⟨ptAdj a⟩⟩, fun _ _ => co _, fun _ _ => ⟨co _, we _⟩⟩

lemma core : ∃ (X Y : ModelCat.{v, u}) (f g : X ⟶ Y),
    ∀ (Z : ModelCat.{v, u}) (h : Z ⟶ X), h ≫ f ≠ h ≫ g := by
  refine ⟨mc PUnit, mc (ULift Bool), ptHom ⟨true⟩, ptHom ⟨false⟩, fun Z h e => ?_⟩
  have e1 := congrArg (fun F => (Subtype.val F).obj (⊥_ Z.carrier)) e
  have e2 : (⟨⟨true⟩⟩ : Ind (ULift.{u} Bool)) = ⟨⟨false⟩⟩ := e1
  simp at e2

theorem result :
    (∃ (X Y : ModelCat.{v, u}) (f g : X ⟶ Y),
      (∀ (Z : ModelCat.{v, u}) (h : Z ⟶ X), h ≫ f ≠ h ≫ g) ∧ ¬ HasEqualizer f g) ∧
    ¬ HasFiniteLimits ModelCat.{v, u} ∧
    IsEmpty (ModelCategory ModelCat.{v, u}) := by
  obtain ⟨X, Y, f, g, h⟩ := core.{v, u}
  have hn : ¬ HasEqualizer f g := fun _ => h _ (equalizer.ι f g) (equalizer.condition f g)
  have hl : ¬ HasFiniteLimits ModelCat.{v, u} := fun _ => hn inferInstance
  exact ⟨⟨X, Y, f, g, h, hn⟩, hl, ⟨fun m => hl m.cm1a⟩⟩

end OMA.P_mo_198037_c2

theorem OMA.solution : type_of% @OMA.S_mo_198037_c2.main := @OMA.P_mo_198037_c2.result
