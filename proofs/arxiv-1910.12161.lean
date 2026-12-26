import OMAStatements.S_arxiv_1910_12161
import Mathlib

-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_arxiv_1910_12161.main := by
  intro p z hz
  exact (IsAlgClosed.splits p).eval_derivative_div_eval_of_ne_zero hz
