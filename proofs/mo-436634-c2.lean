import OMAStatements.S_mo_436634_c2
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Group.Basic

open OMA.S_mo_436634_c2

theorem OMA.solution : type_of% @OMA.S_mo_436634_c2.main := by
  intro K _ u w b c _ _
  refine ⟨?_,?_,?_,?_,?_⟩
  · constructor
    · intro h
      have e := congrArg Prod.snd (h (1,0))
      simpa only [phi,changeFrame,one_mul,mul_one] using e
    · intro h z
      apply Prod.ext
      · simp [phi,changeFrame]
      · change c * (1*u*z.1) = w*u⁻¹*(b*z.1)
        rw [one_mul,← mul_assoc,h,mul_assoc]
  · intro z
    simp [phi]
  · intro hb x y
    constructor
    · rintro ⟨t,e⟩
      have hx : 0 = t*x := congrArg Prod.fst e
      have hy : b*x = t*y := congrArg Prod.snd e
      rcases mul_eq_zero.mp hx.symm with h | h
      · rw [h,zero_mul] at hy
        exact (mul_eq_zero.mp hy).resolve_left hb
      · exact h
    · rintro rfl
      exact ⟨0,by simp [phi]⟩
  · intro g e
    constructor
    · rintro ⟨d,hd⟩
      omega
    · intro h
      exact ⟨g - 1 - e/2, by omega⟩
  · intro g d
    omega
