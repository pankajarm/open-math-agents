import OMAStatements.S_mo_445326_c2
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Abel

open OMA.S_mo_445326_c2

theorem OMA.solution : type_of% @OMA.S_mo_445326_c2.main := by
  intro V _ _ m bar N hbar hmul hn hc hl hr u v
  refine ⟨?_, ?_, ?_⟩
  · intro a x b
    have hl' : m (bar x) (m x v) = N x • v := by
      have h := hl (bar x) v
      rw [hbar, hn] at h
      exact h
    apply Prod.ext
    · simp only [act, adj]
      rw [smul_add, map_add, map_smul, hl, smul_smul, mul_comm b a, sub_smul]
      abel
    · simp only [act, adj]
      rw [smul_add, map_add, map_smul, hl', smul_smul, sub_smul]
      abel
  · rw [hc, hn, sub_self]
  · simp only [adj]
    rw [hr, hmul, hbar, hr, sub_self, sub_self]
