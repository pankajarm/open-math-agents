import OMAStatements.S_mo_219104_c2
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Algebra.Group.Action.Prod
import Mathlib.Logic.ExistsUnique

open OMA.S_mo_219104_c2

open MulAction

theorem OMA.solution : type_of% @OMA.S_mo_219104_c2.main := by
  classical
  intro G X Y _ _ _ _ _ _
  constructor
  · rw [← sum_card_fixedBy_eq_card_orbits_mul_card_group]
    apply Finset.sum_congr rfl
    intro g _
    unfold charOn
    rw [← Fintype.card_prod]
    apply Fintype.card_congr
    exact {
      toFun := fun p => ⟨(p.1.val,p.2.val),Prod.ext p.1.property p.2.property⟩
      invFun := fun p =>
        (⟨p.val.1,congrArg Prod.fst (mem_fixedBy.mp p.property)⟩,
         ⟨p.val.2,congrArg Prod.snd (mem_fixedBy.mp p.property)⟩)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  intro K M
  constructor
  · intro h
    have well (a b : X × Y) (e : orbitRel G (X × Y) a b) : M a = M b := by
      obtain ⟨g,rfl⟩ := mem_orbit_iff.mp (orbitRel_apply.mp e)
      exact h g b
    refine ⟨Quotient.lift M well,fun _ => rfl,?_⟩
    intro f hf
    funext q
    exact Quotient.inductionOn q hf
  · rintro ⟨f,hf,_⟩ g p
    rw [← hf,← hf p]
    exact congrArg f (Quotient.sound (orbitRel_apply.mpr (mem_orbit_iff.mpr ⟨g,rfl⟩)))
