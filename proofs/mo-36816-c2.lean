import OMAStatements.S_mo_36816_c2
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

open OMA.S_mo_36816_c2

open S

theorem OMA.solution : type_of% @OMA.S_mo_36816_c2.main := by
  intro a ha
  have h₂ : 0 < a+2 := by positivity
  refine ⟨?_,?_,?_,?_⟩
  · simp only [dual]
    field_simp
    ring
  · intro g
    cases g <;> simp only [diagonal, dual] <;> field_simp <;> ring
  · intro r _ _ _ j g
    have hsum : diagonal a j s12 + diagonal a j s13 + diagonal a j s23 =
        (a-1)/a := by
      simp only [diagonal]
      field_simp
      ring
    have hcross : diagonal a j e + a*diagonal a j cycle + a*diagonal a j rev = 0 := by
      simp only [diagonal]
      field_simp
      ring
    cases g <;> simp only [walk, hsum, hcross, mul_zero, zero_div, add_zero]
    all_goals simp only [diagonal] <;> field_simp <;> ring
  · intro g
    cases g <;> norm_num [diagonal,dotPerm]
