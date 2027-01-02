import OMAStatements.S_mo_401171_c2
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Prod
import Mathlib.Tactic.Abel

open OMA.S_mo_401171_c2

theorem OMA.solution : type_of% @OMA.S_mo_401171_c2.main := by
  intro D H _ _ δ u v kernel exactness agree
  have power (m : D × D) :
      S (S m) = -m ∧ R (R (R m)) = -m ∧ res6 m = R m + R m := by
    refine ⟨?_,?_,?_⟩ <;> apply Prod.ext <;> simp [R,S,res6] <;> abel
  have zero (h : H) : u h = 0 ∧ v h = 0 := by
    obtain ⟨_,e,s⟩ := agree h
    have a : (v h).1 + (v h).2 = (v h).2 := congrArg Prod.snd e
    have b : (v h).1 = 0 := add_right_cancel (a.trans (zero_add _).symm)
    have c : -(v h).2 = (v h).1 := congrArg Prod.fst e
    have z : v h = 0 := Prod.ext b (neg_eq_zero.mp (c.trans b))
    exact ⟨s.trans z,z⟩
  have ker (m : D × D) : δ m = 0 ↔ ∃ t : D, m.1-m.2 = t+t := by
    rw [kernel]
    constructor
    · rintro ⟨x,y,z,rfl⟩
      refine ⟨-x.2-(R y).1+(R y).2+z.1-z.2,?_⟩
      rw [(power y).2.2]
      simp only [res4,S,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub]
      abel
    rintro ⟨t,ht⟩
    refine ⟨(m.2,0),0,(t,0),?_⟩
    apply Prod.ext
    · simp [res4,res6,S,R]
      exact (sub_eq_iff_eq_add.mp ht).trans (add_comm _ _)
    simp [res4,res6,S,R]
  have reduce (m : D × D) : δ m = δ (m.1-m.2,0) := by
    rw [← sub_eq_zero,← map_sub,ker]
    refine ⟨0,?_⟩
    simp
  refine ⟨power,zero,reduce,?_,?_⟩
  · intro h
    obtain ⟨m,hm⟩ := (exactness h).mp (zero h)
    exact ⟨m.1-m.2,(reduce m).symm.trans hm⟩
  intro x y
  rw [← sub_eq_zero,← map_sub,ker]
  simp
