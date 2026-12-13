import OMAStatements.S_mo_366411
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

open MeasureTheory Set in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_366411.main) := by
  intro h
  have hf : LocallyIntegrable (fun x : ℝ => x ^ (-1/2 : ℝ)) volume := by
    intro x
    refine ⟨Icc (x-1) (x+1), Icc_mem_nhds (by linarith) (by linarith), ?_⟩
    have := intervalIntegral.intervalIntegrable_rpow' (a := x-1) (b := x+1) (r := -1/2)
      (by norm_num)
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mp this
  have h2 := (h _ hf).integrableOn_isCompact (isCompact_Icc (a := (0:ℝ)) (b := 1))
  have h3 : IntegrableOn (fun x : ℝ => x ^ (-1 : ℝ)) (Ioo 0 1) volume := by
    have h4 := h2.mono_set Ioo_subset_Icc_self
    refine h4.congr_fun ?_ measurableSet_Ioo
    intro x hx
    simp only
    rw [← Real.rpow_add hx.1]
    norm_num
  have := (intervalIntegral.integrableOn_Ioo_rpow_iff (s := -1) (t := 1) one_pos).mp h3
  norm_num at this
