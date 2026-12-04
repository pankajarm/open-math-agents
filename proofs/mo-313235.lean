import OMAStatements.S_mo_313235
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_313235.main := by
  intro L h1 h2
  have hL : 0 < L := lt_trans Real.pi_pos h1
  have hp := Real.pi_pos
  refine ⟨?_, ?_⟩
  · have h3 : Real.pi / L < 1 := (div_lt_one hL).2 h1
    have h4 : 0 < Real.pi / L := div_pos hp hL
    nlinarith
  · intro n hn
    have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
    have h5 : L ≤ (n:ℝ) * Real.pi := by nlinarith
    have h6 : 1 ≤ ((n:ℝ) * Real.pi) / L := (one_le_div hL).2 h5
    nlinarith
