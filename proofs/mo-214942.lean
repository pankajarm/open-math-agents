import OMAStatements.S_mo_214942
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_214942.main := by
  intro t ht m
  have h := tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact (a := 1 / (4 * t)) (by positivity) (m : ℝ)
  have h2 := h.mul_const (1 / Real.sqrt (4 * Real.pi * t))
  rw [zero_mul] at h2
  refine h2.congr (fun x => ?_)
  rw [Real.rpow_natCast]
  have e : -x ^ 2 / (4 * t) = -(1 / (4 * t)) * x ^ 2 := by ring
  rw [e]
  ring

