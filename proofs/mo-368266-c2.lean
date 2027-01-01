import OMAStatements.S_mo_368266_c2
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

open OMA.S_mo_368266_c2

theorem OMA.solution : type_of% @OMA.S_mo_368266_c2.main := by
  rintro K _ σ e hσ he ⟨x,hx⟩
  have surj (c : K) : ∃ d, valid σ c d := by
    refine ⟨-e * (σ c*c),?_⟩
    unfold valid
    rw [map_mul,map_neg,map_mul,hσ]
    linear_combination -(σ c*c) * he
  refine ⟨surj,?_,?_,?_⟩
  · intro c
    unfold valid
    rw [map_zero,add_zero,zero_add]
    constructor
    · intro h
      rcases mul_eq_zero.mp h with h|h
      · rw [← hσ c,h,map_zero]
      · exact h
    · intro h
      rw [h,mul_zero]
  · intro c d b f hc hb
    unfold valid at hc hb
    constructor
    · unfold valid
      rw [map_sub,map_add,map_mul,hσ,map_add]
      linear_combination hc + hb
    · constructor
      · rintro rfl
        refine ⟨f-d,?_,?_⟩
        · unfold valid
          rw [map_sub,map_zero,zero_mul]
          linear_combination hb - hc
        · simp [mul]
      · rintro ⟨t,ht,h⟩
        have h1 : c + 0 = b := congrArg Prod.fst h
        simpa using h1
  · obtain ⟨d,hd⟩ := surj x
    obtain ⟨f,hf⟩ := surj 1
    refine ⟨x,d,1,f,hd,hf,?_⟩
    intro h
    have h2 : d+f-σ x*1 = f+d-σ 1*x := congrArg Prod.snd h
    rw [map_one,one_mul,mul_one,add_comm f d] at h2
    apply hx
    linear_combination -h2
