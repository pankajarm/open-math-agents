import OMAStatements.S_mo_28636
import Mathlib
-- Credit: @pankajarm

open CategoryTheory

def OMA.mo28636F (D : Type) [SmallCategory D] (d : D) :
    (yoneda.obj d).Elementsᵒᵖ ⥤ Over d where
  obj x := Over.mk x.unop.2
  map {x y} φ := Over.homMk φ.unop.1.unop (by
    have h := φ.unop.2
    simpa using h)
  map_id x := by ext; rfl
  map_comp f g := by ext; rfl

def OMA.mo28636G (D : Type) [SmallCategory D] (d : D) :
    Over d ⥤ (yoneda.obj d).Elementsᵒᵖ where
  obj Y := Opposite.op ⟨Opposite.op Y.left, Y.hom⟩
  map {Y Z} ψ := Quiver.Hom.op ⟨ψ.left.op, by simp⟩
  map_id Y := by rfl
  map_comp f g := by rfl

def OMA.mo28636E (D : Type) [SmallCategory D] (d : D) :
    (yoneda.obj d).Elementsᵒᵖ ≌ Over d :=
  CategoryTheory.Equivalence.mk (OMA.mo28636F D d) (OMA.mo28636G D d)
    (NatIso.ofComponents (fun x => Iso.refl _) (by
      intro x y f
      simp only [Iso.refl_hom, Functor.id_map]
      erw [Category.comp_id, Category.id_comp]
      apply Quiver.Hom.unop_inj
      apply Subtype.ext
      rfl))
    (NatIso.ofComponents (fun Y => Over.isoMk (Iso.refl _) (by simp [OMA.mo28636F, OMA.mo28636G]))
      (by intros; ext; simp [OMA.mo28636F, OMA.mo28636G]; rfl))

theorem OMA.solution : type_of% @OMA.S_mo_28636.main := by
  intro D _ d
  exact ⟨OMA.mo28636E D d, ⟨NatIso.ofComponents (fun x => Iso.refl _) (by
    intro x y f
    simp only [Iso.refl_hom]
    erw [Category.comp_id, Category.id_comp]
    rfl)⟩⟩
