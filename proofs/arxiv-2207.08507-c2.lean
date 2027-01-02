import OMAStatements.S_arxiv_2207_08507_c2
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Linarith

open OMA.S_arxiv_2207_08507_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2207_08507_c2.main := by
  intro X Y P T classify reflect form exotic
  have criterion (x : X) : x = Y 7 0 ↔ T x = 0 ∧ 900 < P x ∧ P x < 2916 := by
    constructor
    · rintro rfl
      rw [form, exotic]
      decide
    obtain ⟨m, t, rfl⟩ := classify x
    rw [form, exotic]
    rintro ⟨rfl, lo, hi⟩
    have small : -9 < 2*m-7 ∧ 2*m-7 < 9 := by
      constructor
      · apply lt_of_not_ge
        intro h
        nlinarith only [hi, mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr h), h]
      · apply lt_of_not_ge
        intro h
        nlinarith only [hi, mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr h), h]
    have large : 2*m-7 < -5 ∨ 5 < 2*m-7 := by
      by_cases h : 2*m-7 < -5
      · exact Or.inl h
      right
      apply lt_of_not_ge
      intro h'
      have mul := mul_nonneg (sub_nonneg.mpr (le_of_not_gt h)) (sub_nonneg.mpr h')
      nlinarith only [lo, mul]
    have cases : m = 0 ∨ m = 7 := by omega
    rcases cases with rfl | rfl
    · simpa using reflect 0 0
    · rfl
  refine ⟨criterion, ⟨Y 6 0, exotic _ _, ?_, ?_⟩, ⟨Y 8 0, exotic _ _, ?_, ?_⟩⟩
  · rw [form]
    decide
  · rw [ne_eq, criterion, form, exotic]
    decide
  · rw [form]
    decide
  · rw [ne_eq, criterion, form, exotic]
    decide
