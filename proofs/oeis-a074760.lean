import OMAStatements.S_oeis_a074760
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a074760.main := by
  intro n
  unfold OMA.S_oeis_a074760.a
  rcases h : ([0, 2, 3, 0, 9, 5, 7, 0, 8, 9, 6, 6, 1, 2, 1, 0, 3, 3, 8, 1, 4, 3, 1, 0, 2, 4, 7, 9, 0, 6, 4, 9, 5, 2, 9, 1, 6, 2, 1, 9, 3, 2, 1, 2, 7, 1, 5, 2, 0, 5, 0, 7, 5, 9, 5, 2, 5, 3, 9, 2, 0, 7, 2, 2, 1, 2, 9, 7, 1, 3, 5, 6, 4, 7, 6, 7, 2, 4, 5, 7, 9, 9, 7, 0, 7, 9, 8, 5, 6, 9, 5, 1, 1, 7, 0, 9, 8, 3, 3, 3] : List ℕ)[n]? with _ | x
  · simp
  · have hx := List.mem_of_getElem? h
    simp only [Option.getD_some]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    omega

