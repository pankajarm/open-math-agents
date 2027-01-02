import OMAStatements.S_mo_403457_c2
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Module.Pi
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open OMA.S_mo_403457_c2 Finset

theorem OMA.solution : type_of% @OMA.S_mo_403457_c2.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro v g k
    funext r
    simp only [right, mul_sum, sum_mul, mul_assoc]
    rw [sum_comm]
  · intro v t i j
    funext r
    by_cases h : r = j
    · simp [right, step, h, mul_add, sum_add_distrib, mul_ite, mul_comm]
    · simp [right, step, h, mul_ite]
  · intro v
    refine ⟨?_, ?_, ?_⟩
    · funext r
      simp [quadratic, sum_apply, step, Ix]
    · funext r
      simp [cubic, sum_apply, step, Ix]
      ring
    · funext r
      fin_cases r <;> simp +decide [compactCasimir, rot, step] <;> ring
