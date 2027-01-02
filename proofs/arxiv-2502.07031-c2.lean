import OMAStatements.S_arxiv_2502_07031_c2
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

open OMA.S_arxiv_2502_07031_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2502_07031_c2.main := by
  intro K _ _ a b c d x y z T det lo hi nz hx hy desc
  have test (m : Nat) : T m ↔ z^m = 1 := by
    rw [desc]
    constructor
    · rintro ⟨u,hu,e⟩
      exact mul_right_cancel₀ hu (e.trans (one_mul u).symm)
    · exact fun h => ⟨1,one_ne_zero,by rw [h,one_mul]⟩
  have hd : (a : K)*d - b*c = 1 := by exact_mod_cast det
  have charpoly : z^2 - ((a+d : ℤ) : K)*z + 1 = 0 := by
    rw [Int.cast_add]
    rcases nz with nx|ny
    · apply (mul_eq_zero.mp (show (z^2 - ((a:K)+d)*z + 1)*x = 0 by
        linear_combination ((d:K)-z)*hx - (b:K)*hy - x*hd)).resolve_right nx
    · apply (mul_eq_zero.mp (show (z^2 - ((a:K)+d)*z + 1)*y = 0 by
        linear_combination ((a:K)-z)*hy - (c:K)*hx - y*hd)).resolve_right ny
  by_cases tr : a+d = 1
  · rw [tr] at charpoly
    norm_num at charpoly
    have h3 : z^3 = -1 := by linear_combination (z+1)*charpoly
    have h6 : z^6 = 1 := by linear_combination (z^3-1)*h3
    have h2 : z^2 ≠ 1 := by
      intro he
      have h : (3:K) = 0 := by linear_combination (z+2)*charpoly - (z+1)*he
      norm_num at h
    have ht := (test 6).mpr h6
    refine ⟨Or.inr (Or.inr (Or.inr ht)), fun _ => tr, fun _ => ⟨ht, ?_⟩⟩
    intro m hm hm' he
    have e := (test m).mp he
    interval_cases m
    · exact h2 (by linear_combination (z+1)*e)
    · exact h2 e
    · have h : (2:K) = 0 := by linear_combination h3 - e
      norm_num at h
    · exact h2 (by linear_combination h6 - z^2*e)
    · exact h2 (by linear_combination (z+1)*h6 - (z+1)*z*e)
  · have small : T 2 ∨ T 3 ∨ T 4 := by
      have et : a+d = -2 ∨ a+d = -1 ∨ a+d = 0 ∨ a+d = 2 := by omega
      rcases et with et|et|et|et <;> rw [et] at charpoly <;> norm_num at charpoly
      · left
        have h : (z+1)*(z+1) = 0 := by linear_combination charpoly
        have v := mul_self_eq_zero.mp h
        exact (test 2).mpr (by linear_combination (z-1)*v)
      · exact Or.inr (Or.inl ((test 3).mpr (by linear_combination (z-1)*charpoly)))
      · exact Or.inr (Or.inr ((test 4).mpr (by linear_combination (z^2-1)*charpoly)))
      · left
        have h : (z-1)*(z-1) = 0 := by linear_combination charpoly
        have v := mul_self_eq_zero.mp h
        exact (test 2).mpr (by linear_combination (z+1)*v)
    refine ⟨?_, ?_, fun h => (tr h).elim⟩
    · rcases small with h|h|h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
    · intro h
      rcases small with v|v|v
      · exact (h.2 2 (by decide) (by decide) v).elim
      · exact (h.2 3 (by decide) (by decide) v).elim
      · exact (h.2 4 (by decide) (by decide) v).elim
