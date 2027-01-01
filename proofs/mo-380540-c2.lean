import OMAStatements.S_mo_380540_c2
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Tactic.Ring

open OMA.S_mo_380540_c2

theorem OMA.solution : type_of% @OMA.S_mo_380540_c2.main := by
  intro R S _ _ _ f g π reg onto ker d
  have zg : π g = 0 := (ker g).mpr (dvd_refl g)
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro x y h
    change f * x = f * y at h
    exact sub_eq_zero.mp (reg (x-y) (by rw [mul_sub,h,sub_self]))
  · intro x y
    dsimp [d]
    constructor <;> ring
  · intro x
    dsimp [d]
    rw [← map_mul, ker]
  · intro a b
    constructor
    · rintro ⟨t,ht⟩
      obtain ⟨u,rfl⟩ := onto t
      have z : π (a-b-f*u) = 0 := by
        rw [map_sub,map_sub,map_mul,ht]
        exact sub_self _
      obtain ⟨v,hv⟩ := (ker _).mp z
      refine ⟨u,v,?_⟩
      rw [← hv]
      ring
    · rintro ⟨u,v,h⟩
      refine ⟨π u,?_⟩
      rw [← map_sub,h,map_add,map_mul,map_mul,zg,zero_mul,add_zero]
  · intro eq
    have hz (t : S) : d t = 0 := by
      dsimp [d]
      rw [← eq,zg,zero_mul]
    exact ⟨hz,1,one_ne_zero,hz 1⟩
