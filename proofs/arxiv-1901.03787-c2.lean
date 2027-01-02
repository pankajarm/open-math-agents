import OMAStatements.S_arxiv_1901_03787_c2
import Mathlib.Data.Nat.Basic
import Mathlib.Data.List.Basic
import Mathlib.Algebra.Group.Defs

open OMA.S_arxiv_1901_03787_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_1901_03787_c2.main := by
  have power : ∀ i : Nat, ∃ k : Nat, 2*3^(i+2) = 18 + 36*k := by
    intro i
    induction i with
    | zero => exact ⟨0,rfl⟩
    | succ i ih =>
      obtain ⟨k,hk⟩ := ih
      refine ⟨3*k+1, ?_⟩
      rw [Nat.succ_add, Nat.pow_succ, ← Nat.mul_assoc]
      omega
  have grading : ∀ l : List Nat, ∃ k : Nat, weight l = 8*l.length + 36*k := by
    intro l
    induction l with
    | nil => exact ⟨0,rfl⟩
    | cons i l ih =>
      obtain ⟨k,hk⟩ := ih
      obtain ⟨a,ha⟩ := power i
      refine ⟨a+k, ?_⟩
      rw [weight, List.length_cons]
      omega
  have bound : ∀ l h m j r, possible l h m j r →
      h+j = 1 ∧ 13+4*h ≤ r ∧ 8*l.length + 108 + 36*h ≤ weight l := by
    rintro l h m j r ⟨a,b,c,d,e⟩
    obtain ⟨k,hk⟩ := grading l
    obtain ⟨t,ht⟩ := grading m
    rcases (show h = 0 ∨ h = 1 by omega) with rfl|rfl <;>
      rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl <;>
      by_cases kr : k = t+3 <;> omega
  refine ⟨bound, ?_, by unfold possible; decide, by unfold possible; decide⟩
  intro l h hh hl hw m j r
  constructor
  · intro t
    have := bound _ _ _ _ _ t
    omega
  · intro t
    have := bound _ _ _ _ _ t
    unfold possible at t
    omega
