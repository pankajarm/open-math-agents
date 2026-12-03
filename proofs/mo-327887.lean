import OMAStatements.S_mo_327887
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_327887.main := by
  intro h
  have h2 : DifferentiableAt ℝ (fun y : ℝ => Real.exp (-|1+y|/4)) 1 := by
    have : DifferentiableAt ℝ (fun y : ℝ => |1+y|) 1 :=
      (differentiableAt_id.const_add 1).abs (by norm_num)
    exact ((this.neg).div_const 4).exp
  have h1 : DifferentiableAt ℝ (fun y : ℝ => Real.exp (-|1-y|/4)) 1 := by
    have := h.sub h2
    refine this.congr_of_eventuallyEq ?_
    filter_upwards with y
    simp [OMA.S_mo_327887.displayed]
  have h3 : DifferentiableAt ℝ (fun y : ℝ => Real.log (Real.exp (-|1-y|/4))) 1 :=
    h1.log (by positivity)
  have h4 : DifferentiableAt ℝ (fun z : ℝ => -4 * Real.log (Real.exp (-|1-(1-z)|/4))) 0 := by
    have hc : DifferentiableAt ℝ (fun z : ℝ => 1 - z) 0 :=
      (differentiableAt_const _).sub differentiableAt_id
    have := (show DifferentiableAt ℝ (fun y : ℝ => Real.log (Real.exp (-|1-y|/4))) (1 - 0) by
      simpa using h3).comp 0 hc
    exact (this.const_mul (-4))
  apply not_differentiableAt_abs_zero
  refine h4.congr_of_eventuallyEq ?_
  filter_upwards with z
  simp [Real.log_exp]
  ring
