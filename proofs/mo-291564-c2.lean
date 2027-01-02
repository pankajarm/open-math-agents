import OMAStatements.S_mo_291564_c2
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

open OMA.S_mo_291564_c2

theorem OMA.solution : type_of% @OMA.S_mo_291564_c2.main := by
  intro v g h t
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [ev, R, mul]
    ring
  · apply Prod.ext
    · rfl
    · apply Prod.ext
      · simp only [R, mul]
        ring
      · simp only [R, mul]
        ring
  · simp only [ev, R, X]
    ring
  · simp only [ev, R, Y]
    ring
  · simp only [ev, Y, X]
    ring
  · simp only [ev, Y, X]
    ring
