import OMAStatements.S_mo_444152
import Mathlib

namespace W245c

open CategoryTheory Limits

universe u v u' v'

variable {J : Type u} [Category.{v} J] {C : Type u'} [Category.{v'} C] {F : J ⥤ C}

def coneInit (c : Cone F) (h : IsInitial c.pt) : IsInitial c :=
  IsInitial.ofUniqueHom (fun c' => { hom := h.to c'.pt, w := fun _ => h.hom_ext _ _ })
    (fun _ _ => ConeMorphism.ext _ _ (h.hom_ext _ _))

def coconeTerm (c : Cocone F) (h : IsTerminal c.pt) : IsTerminal c :=
  IsTerminal.ofUniqueHom (fun c' => { hom := h.from c'.pt, w := fun _ => h.hom_ext _ _ })
    (fun _ _ => CoconeMorphism.ext _ _ (h.hom_ext _ _))

def cone0 (Z : C) (hZ : IsInitial Z) : Cone F where
  pt := Z
  π := { app := fun j => hZ.to (F.obj j), naturality := fun _ _ _ => hZ.hom_ext _ _ }

def cocone0 (Z : C) (hZ : IsTerminal Z) : Cocone F where
  pt := Z
  ι := { app := fun j => hZ.from (F.obj j), naturality := fun _ _ _ => hZ.hom_ext _ _ }

end W245c

open CategoryTheory Limits in
theorem OMA.solution : type_of% @OMA.S_mo_444152.main := by
  intro J _ C _ F
  refine ⟨fun Z hZ => ⟨⟨W245c.cone0 Z hZ, rfl, ⟨W245c.coneInit _ hZ⟩⟩, fun c => ⟨?_, ?_⟩⟩,
    fun Z hZ => ⟨⟨W245c.cocone0 Z hZ, rfl, ⟨W245c.coconeTerm _ hZ⟩⟩, fun c => ⟨?_, ?_⟩⟩⟩
  · rintro ⟨hc⟩
    have e := hc.uniqueUpToIso (W245c.coneInit (W245c.cone0 Z hZ) hZ)
    exact ⟨IsInitial.ofIso hZ ((Cone.forget F).mapIso e).symm⟩
  · rintro ⟨h⟩
    exact ⟨W245c.coneInit c h⟩
  · rintro ⟨hc⟩
    have e := hc.uniqueUpToIso (W245c.coconeTerm (W245c.cocone0 Z hZ) hZ)
    exact ⟨IsTerminal.ofIso hZ ((Cocone.forget F).mapIso e).symm⟩
  · rintro ⟨h⟩
    exact ⟨W245c.coconeTerm c h⟩
