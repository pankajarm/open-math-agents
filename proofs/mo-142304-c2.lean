import OMAStatements.S_mo_142304_c2
import Mathlib.Algebra.Module.LinearMap.Prod
import Mathlib.Algebra.Field.Basic

open OMA.S_mo_142304_c2

theorem OMA.solution : type_of% @OMA.S_mo_142304_c2.main := by
  intro K R V M _ _ _ _ _ _ _ f p hp ex
  have applyCols (a b : V) (x y : K) :
      (p.comp (columns a b)) (x,y) = x • p a + y • p b := by
    change p (x • a + y • b) = _
    rw [map_add,map_smul,map_smul]
  have rel (a b : V) : p a = p b ↔ ∃ r, f r = a-b := by
    rw [← ex, map_sub, sub_eq_zero]
  constructor
  · intro g
    obtain ⟨a,ha⟩ := hp (g (1,0))
    obtain ⟨b,hb⟩ := hp (g (0,1))
    refine ⟨a,b,?_⟩
    apply LinearMap.ext
    rintro ⟨x,y⟩
    rw [applyCols,ha,hb, ← map_smul, ← map_smul, ← map_add]
    simp
  intro a b c d
  constructor
  · intro h
    have e := LinearMap.congr_fun h (1,0)
    have t := LinearMap.congr_fun h (0,1)
    simp only [applyCols,one_smul,zero_smul,add_zero,zero_add] at e t
    obtain ⟨r,hr⟩ := (rel _ _).mp e
    obtain ⟨s,hs⟩ := (rel _ _).mp t
    exact ⟨r,s,hr,hs⟩
  · rintro ⟨r,s,hr,hs⟩
    apply LinearMap.ext
    rintro ⟨x,y⟩
    rw [applyCols, applyCols, (rel a c).mpr ⟨r,hr⟩, (rel b d).mpr ⟨s,hs⟩]
