import OMAStatements.S_mo_159418
import Mathlib

open OMA.S_mo_159418 in
theorem OMA.solution : type_of% @OMA.S_mo_159418.main := by
  refine ⟨![6, 5, 12, 7, 11, 9, 5, 3, 8], ![3, 10, 5, 7, 5, 9, 5, 12, 7],
    (7, 0, 2), (2, 8, 0), 2, 1, ?_, ?_, ?_, ?_, by norm_num, by norm_num, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
