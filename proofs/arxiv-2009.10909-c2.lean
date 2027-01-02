import OMAStatements.S_arxiv_2009_10909_c2
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open OMA.S_arxiv_2009_10909_c2

variable {K : Type} [Field K] [CharZero K]

private theorem oneCalc (x y : K) (h : y ≠ 0) (h₁ : 1+y ≠ 0) :
    oneSide x y = x*(x-y)/y := by
  unfold oneSide
  field_simp
  ring

private theorem twoCalc (x y : K) (h : y ≠ 0) (h₁ : 1+y ≠ 0) (h₂ : 2+y ≠ 0) :
    twoSide x y = x*(x-y)*(x-1)*(x-1-y)/(2*y*(1+y)) := by
  unfold twoSide
  field_simp
  ring

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2009_10909_c2.main := by
  intro F _ _ x y h h₁ h₁' h₂ h₂'
  have hn := neg_ne_zero.mpr h
  constructor
  · rw [oneCalc x y h h₁,oneCalc x (-y) hn h₁']
    field_simp
    ring
  · rw [twoCalc x y h h₁ h₂,twoCalc x (-y) hn h₁' h₂']
    unfold splitTerm
    field_simp
    ring
