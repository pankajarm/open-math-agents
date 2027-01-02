import OMAStatements.S_arxiv_2203_15079_c2
import Mathlib.Data.Nat.ModEq

open OMA.S_arxiv_2203_15079_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2203_15079_c2.main := by
  intro n c i j hn hi hj
  have formula (n c i j : Nat) (hj : j < n) :
      step n c i j ↔ (i+1) % n = j := by
    unfold step
    rw [Nat.add_assoc]
    constructor
    · intro h
      have r : Nat.ModEq n (i+1) j := Nat.ModEq.add_left_cancel' c h
      change (i+1) % n = j % n at r
      rw [Nat.mod_eq_of_lt hj] at r
      exact r
    · intro h
      have r : Nat.ModEq n (i+1) j := by
        unfold Nat.ModEq
        rw [h, Nat.mod_eq_of_lt hj]
      exact r.add_left c
  refine ⟨formula n c i j hj, ?_⟩
  intro move e c' he ei ej
  have next := (formula n c i j hj).mp move
  have small (u) (hu : u < n) (eu : e ≠ u) : reindex e u < n-1 := by
    unfold reindex
    split <;> omega
  refine ⟨small i hi ei, small j hj ej, (formula _ _ _ _ (small j hj ej)).mpr ?_⟩
  by_cases last : i+1 = n
  · rw [last, Nat.mod_self] at next
    have left : reindex e i + 1 = n-1 := by unfold reindex; split <;> omega
    rw [left, Nat.mod_self]
    unfold reindex
    split <;> omega
  · rw [Nat.mod_eq_of_lt (by omega : i+1 < n)] at next
    have adj : reindex e i + 1 = reindex e j := by
      unfold reindex
      split <;> split <;> omega
    rw [adj, Nat.mod_eq_of_lt (small j hj ej)]
