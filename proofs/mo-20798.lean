import OMAStatements.S_mo_20798
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_20798.main := by
  intro N hN
  constructor
  · ext a
    simp only [Set.mem_setOf_eq, Set.mem_Icc, max_lt_iff, abs_lt]
    omega
  · simp only [Int.card_Icc]
    omega
