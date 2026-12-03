import OMAStatements.S_mo_172463
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_172463.main := by
  refine ⟨?_, ?_⟩
  · intro a p K i j
    have h1 : (0:ℝ) < 1 + a^2 := by positivity
    fin_cases i <;> fin_cases j <;>
      simp [K, p, Fin.sum_univ_two] <;> field_simp
  · have hc : Continuous (fun a : ℝ => (a / (1 + a^2))^2) := by
      apply Continuous.pow
      apply Continuous.div continuous_id (by fun_prop)
      intro x; positivity
    simpa using hc.tendsto 0

