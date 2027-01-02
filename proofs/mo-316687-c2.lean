import OMAStatements.S_mo_316687_c2
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Abel

open OMA.S_mo_316687_c2

theorem OMA.solution : type_of% @OMA.S_mo_316687_c2.main := by
  intro A B C _ _ _ d D w b sq dw hB hC
  have det (z : B) : D (detC w z) = (b + D z) + (b + D z) := by
    rw [detC,map_add,map_add,dw]
    abel
  have ok (z : B) : Lift d D w (detC w z) 0 ↔ Extends D b z := by
    constructor
    · intro h
      exact hC _ ((det z).symm.trans h.1)
    intro h
    unfold Extends at h
    exact ⟨by rw [det,h,zero_add],z,by rw [map_zero,add_zero]; rfl⟩
  have normalize (x : B) (y : A) (h : Lift d D w x y) :
      ∃ z, Extends D b z ∧ Gauge d x y (detC w z) 0 := by
    obtain ⟨cycle,z,hz⟩ := h
    have eq : detC w z = x + d (-y) := by
      rw [hz,map_neg,detC]
      abel
    refine ⟨z,?_, -y,0,eq,by abel⟩
    apply hC
    rw [← det,eq,map_add,cycle,sq,zero_add]
  refine ⟨ok,normalize,?_,?_,?_⟩
  · intro z z'
    constructor
    · rintro ⟨t,u,ht,hu⟩
      rw [zero_add] at hu
      have e : t = -u + -u := by
        rw [show -u + -u = -(u+u) by abel]
        exact eq_neg_of_add_eq_zero_left hu.symm
      rw [e,map_add] at ht
      refine ⟨-u,hB _ _ ?_⟩
      apply add_left_cancel (a := w)
      exact ht.trans (by unfold detC; abel)
    rintro ⟨u,rfl⟩
    exact ⟨u+u,-u,by rw [map_add]; unfold detC; abel,by abel⟩
  · intro z u
    rw [map_add,sq,add_zero]
  constructor
  · rintro ⟨x,y,h⟩
    obtain ⟨z,hz,_⟩ := normalize x y h
    have e : b = -D z := eq_neg_of_add_eq_zero_left hz
    exact ⟨-z,by rw [map_neg,← e]⟩
  rintro ⟨v,hv⟩
  exact ⟨detC w (-v),0,(ok _).mpr (by unfold Extends; rw [map_neg,hv,add_neg_cancel])⟩
