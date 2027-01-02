import OMAStatements.S_arxiv_2201_07847_c2
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open OMA.S_arxiv_2201_07847_c2

open Finset

theorem OMA.solution : type_of% @OMA.S_arxiv_2201_07847_c2.main := by
  intro k _ _ _ a b v hv hvq
  have allLines : freeLines k = 1 + (Fintype.card k : ℝ) := by
    simp [freeLines]
  have count : killed a b = (if a = 0 ∧ b = 0 then 1 + (Fintype.card k : ℝ) else 1) := by
    by_cases hb : b = 0
    · by_cases ha : a = 0
      · simp [killed,ha,hb]
      · simp [killed,ha,hb]
    · let t : k := -a/b
      have root : a+b*t = 0 := by
        unfold t
        field_simp
        ring
      have single : (∑ c : k, if a+b*c = 0 then (1:ℝ) else 0) = 1 := by
        rw [sum_eq_single_of_mem t (mem_univ _),if_pos root]
        intro c _ ne
        apply if_neg
        intro eq
        apply ne
        exact mul_left_cancel₀ hb (add_left_cancel (eq.trans root.symm))
      simp [killed,hb,single]
  refine ⟨count,?_⟩
  unfold full
  rw [count,allLines,←hvq]
  by_cases zero : a = 0 ∧ b = 0
  · rw [if_pos zero, if_pos zero]
    ring
  · rw [if_neg zero, if_neg zero]
    field_simp
    ring
