import OMAStatements.S_mo_347312
import Mathlib
-- Credit: @pankajarm

open CategoryTheory OMA.S_mo_347312

namespace OMA.X216w2_347312

variable {k A : Type} [CommRing k] [CommRing A] [Algebra k A]

theorem paHom_ext {X Y : PAObj k A} (f g : PAHom X Y) (h : f.hom = g.hom) : f = g := by
  cases f; cases g; cases h; rfl

noncomputable def paId (X : PAObj k A) : PAHom X X := ⟨AlgHom.id k _, by rw [AlgHom.comp_id]⟩

noncomputable def paComp {X Y Z : PAObj k A} (f : PAHom X Y) (g : PAHom Y Z) : PAHom X Z :=
  ⟨g.hom.comp f.hom, by rw [← AlgHom.comp_assoc, g.comm, f.comm]⟩

noncomputable instance paCat : SmallCategory (PAObj k A) where
  Hom X Y := PAHom X Y
  id X := paId X
  comp f g := paComp f g
  id_comp f := paHom_ext _ _ (AlgHom.comp_id _)
  comp_id f := paHom_ext _ _ (AlgHom.id_comp _)
  assoc f g h := paHom_ext _ _ (AlgHom.comp_assoc _ _ _).symm

theorem cuHom_ext {X Y : CUObj k A} (f g : CUHom X Y) (h : f.toPA = g.toPA) : f = g := by
  cases f; cases g; cases h; rfl

noncomputable def cuId (X : CUObj k A) : CUHom X X := ⟨paId X.base, rfl⟩

noncomputable def cuComp {X Y Z : CUObj k A} (f : CUHom X Y) (g : CUHom Y Z) : CUHom X Z :=
  ⟨paComp f.toPA g.toPA, by
    show g.toPA.hom (f.toPA.hom X.elem) = Z.elem
    rw [f.map_elem, g.map_elem]⟩

noncomputable instance cuCat : SmallCategory (CUObj k A) where
  Hom X Y := CUHom X Y
  id X := cuId X
  comp f g := cuComp f g
  id_comp f := cuHom_ext _ _ (paHom_ext _ _ (AlgHom.comp_id _))
  comp_id f := cuHom_ext _ _ (paHom_ext _ _ (AlgHom.id_comp _))
  assoc f g h := cuHom_ext _ _ (paHom_ext _ _ (AlgHom.comp_assoc _ _ _).symm)

noncomputable def forgetF : CUObj k A ⥤ PAObj k A where
  obj X := X.base
  map f := (f : CUHom _ _).toPA
  map_id _ := rfl
  map_comp _ _ := rfl

theorem res (k : Type) [CommRing k] (A : Type) [CommRing A] [Algebra k A] :
    (∃ (_ : SmallCategory (PAObj k A)) (_ : SmallCategory (CUObj k A)),
      ∃ F : CUObj k A ⥤ PAObj k A,
        (∀ X, F.obj X = X.base) ∧
        (∀ (X Y : CUObj k A) (f g : X ⟶ Y), F.map f = F.map g → f = g)) ∧
    (∀ (X Y : CUObj k A) (f : CUHom X Y),
      Y.base.alg Y.elem = X.base.alg X.elem) := by
  refine ⟨⟨paCat, cuCat, forgetF, fun X => rfl, fun _ _ f g h => cuHom_ext f g h⟩, ?_⟩
  intro X Y f
  rw [← f.map_elem, ← AlgHom.comp_apply, f.toPA.comm]

end OMA.X216w2_347312

theorem OMA.solution : type_of% @OMA.S_mo_347312.main :=
  fun k _ A _ _ => OMA.X216w2_347312.res k A
