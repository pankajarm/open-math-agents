import OMAStatements.S_mo_309177
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_309177.main := by
  intro x
  ext z
  split_ifs with h
  · simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
    nlinarith [sq_nonneg z]
  · rw [not_lt] at h
    simp only [Set.mem_ofPred_eq, Set.mem_Icc]
    rw [← abs_le, Real.le_sqrt (abs_nonneg z) (by linarith), sq_abs]
    constructor <;> intro h' <;> linarith
