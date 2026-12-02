import OMAStatements.S_mo_403198
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_403198.main := by
  refine ⟨1, by norm_num, ?_, by norm_num⟩
  have h : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have := Real.log_lt_log (Real.exp_pos 1) h
  rw [Real.log_exp] at this
  exact_mod_cast this
