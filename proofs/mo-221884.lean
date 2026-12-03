import OMAStatements.S_mo_221884
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_221884.main := by
  intro x y
  refine ⟨by ring, by ring, ?_⟩
  intro h
  rcases h with h | h
  · have := sq_pos_of_ne_zero h
    nlinarith [sq_nonneg y]
  · have := sq_pos_of_ne_zero h
    nlinarith [sq_nonneg x]

