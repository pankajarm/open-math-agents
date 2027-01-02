import OMAStatements.S_arxiv_2103_04202_c2
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open OMA.S_arxiv_2103_04202_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2103_04202_c2.main := by
  intro e he hlt
  have one : 1-e ≠ 0 := (sub_pos.mpr hlt).ne'
  have classification : ∀ d, shell e d ↔ d*(1-e) = 2 ∨ d*(1-e) = 6 := by
    intro d
    constructor
    · rintro ⟨a,b,nz,top,bot⟩
      unfold lap at top bot
      by_cases hb : b = 0
      · subst b
        have ha : a ≠ 0 := nz.resolve_right (by simp)
        left
        apply mul_right_cancel₀ ha
        linear_combination -top
      · right
        apply mul_right_cancel₀ (mul_ne_zero hb one)
        linear_combination bot-top
    · rintro (h|h)
      · refine ⟨1,0,Or.inl one_ne_zero,?_,?_⟩ <;> rw [h] <;> unfold lap <;> ring
      · refine ⟨-(1+e),2,Or.inr (by norm_num),?_,?_⟩ <;> rw [h] <;> unfold lap <;> ring
  refine ⟨?_, classification, ?_, ?_⟩
  · intro A B C D p1 pe
    have pa : A = e*(C+(1+e)*D) := by
      apply mul_left_cancel₀ one
      linear_combination pe-e*p1
    refine ⟨C+(1+e)*D,D,?_⟩
    intro r
    linear_combination (1-r)*pa+r*p1
  · intro d
    constructor
    · rintro ⟨_,b,hb,_,h⟩
      apply mul_right_cancel₀ (show 2*b ≠ 0 from mul_ne_zero (by norm_num) hb)
      linear_combination -h
    · rintro rfl
      exact ⟨-1,1,one_ne_zero,by ring,by ring⟩
  · intro d hd small
    rcases (classification d).mp hd with h|h
    · left
      apply (mul_lt_mul_iff_left₀ (sub_pos.mpr hlt)).mp
      linarith
    · right
      apply (mul_le_mul_iff_left₀ (sub_pos.mpr hlt)).mp
      linarith
