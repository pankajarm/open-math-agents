import OMAStatements.S_mo_354480
import Mathlib

namespace OMA.W248c

open CategoryTheory Limits

universe u v u' v'

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
  {L : C ⥤ D} {R : D ⥤ C} (a : L ⊣ R)

theorem cond_iff {X Y : C} (g : L.obj X ⟶ L.obj Y) :
    (a.homEquiv X (L.obj Y) g ≫ a.unit.app (R.obj (L.obj Y)) =
      a.homEquiv X (L.obj Y) g ≫ R.map (L.map (a.unit.app Y))) ↔
    g ≫ L.map (a.unit.app Y) = L.map (a.unit.app X) ≫ L.map (R.map g) := by
  rw [← (a.homEquiv X (L.obj (R.obj (L.obj Y)))).symm.injective.eq_iff,
    Adjunction.homEquiv_naturality_right_symm, Adjunction.homEquiv_naturality_left_symm,
    Equiv.symm_apply_apply, Adjunction.homEquiv_counit, Adjunction.left_triangle_components,
    Adjunction.homEquiv_unit, Category.comp_id, Functor.map_comp]
  exact eq_comm

theorem fac_iff {X Y : C} (g : L.obj X ⟶ L.obj Y) (f : X ⟶ Y) :
    f ≫ a.unit.app Y = a.homEquiv X (L.obj Y) g ↔ L.map f = g := by
  have : f ≫ a.unit.app Y = a.homEquiv X (L.obj Y) (L.map f) := by
    rw [Adjunction.homEquiv_unit]
    exact a.unit.naturality f
  rw [this, (a.homEquiv X (L.obj Y)).injective.eq_iff]

end OMA.W248c

open CategoryTheory Limits in
theorem OMA.solution : type_of% @OMA.S_mo_354480.main := by
  intro C _ D _ L R a Y
  constructor
  · rintro ⟨t⟩ X g hg
    have hc := (OMA.W248c.cond_iff a g).2 hg
    obtain ⟨l, hl⟩ := Fork.IsLimit.lift' t (a.homEquiv X (L.obj Y) g) hc
    refine ⟨l, (OMA.W248c.fac_iff a g l).1 hl, fun f hf => ?_⟩
    apply Fork.IsLimit.hom_ext t
    change f ≫ (OMA.S_mo_354480.unitFork a Y).ι = l ≫ (OMA.S_mo_354480.unitFork a Y).ι
    rw [hl]
    exact (OMA.W248c.fac_iff a g f).2 hf
  · intro H
    refine ⟨Fork.IsLimit.mk' _ fun s => ?_⟩
    have hs : a.homEquiv s.pt (L.obj Y) ((a.homEquiv s.pt (L.obj Y)).symm s.ι) ≫
        a.unit.app (R.obj (L.obj Y)) =
        a.homEquiv s.pt (L.obj Y) ((a.homEquiv s.pt (L.obj Y)).symm s.ι) ≫
          R.map (L.map (a.unit.app Y)) := by
      rw [Equiv.apply_symm_apply]
      exact s.condition
    have ex := H s.pt _ ((OMA.W248c.cond_iff a _).1 hs)
    let f := ex.choose
    have hf : f ≫ a.unit.app Y = s.ι := by
      have := (OMA.W248c.fac_iff a _ f).2 ex.choose_spec.1
      rwa [Equiv.apply_symm_apply] at this
    refine ⟨f, hf, fun {m} hm => ?_⟩
    have hm' : (m : s.pt ⟶ Y) ≫ a.unit.app Y = s.ι := hm
    have key := (OMA.W248c.fac_iff a (X := s.pt) (Y := Y)
      ((a.homEquiv s.pt (L.obj Y)).symm s.ι) m).1 (by rw [Equiv.apply_symm_apply]; exact hm')
    exact ex.choose_spec.2 m key
