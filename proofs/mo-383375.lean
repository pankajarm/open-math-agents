import OMAStatements.S_mo_383375
import Mathlib.Tactic
import Mathlib.Analysis.Analytic.Constructions

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_383375.main) := by
  intro h
  have han : AnalyticOnNhd ℝ (fun x : ℝ => (1 + x ^ 2)⁻¹) Set.univ := by
    intro x _
    have h1 : AnalyticAt ℝ (fun x : ℝ => 1 + x ^ 2) x :=
      analyticAt_const.add (analyticAt_id.pow 2)
    exact h1.inv (by positivity)
  obtain ⟨c, hc⟩ := h _ han ⟨1, fun x => by
    rw [abs_of_pos (by positivity)]
    apply inv_le_one_of_one_le₀
    nlinarith [sq_nonneg x]⟩
  have h0 := hc 0
  have h1 := hc 1
  norm_num at h0 h1
  linarith
