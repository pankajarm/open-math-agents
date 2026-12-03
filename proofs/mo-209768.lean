import OMAStatements.S_mo_209768
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_209768.main := by
  intro a b
  have hd : deriv (fun t : ℝ => a * t + b) = fun _ => a := by
    funext x
    simp [deriv_add_const]
  refine ⟨fun x => ?_, fun s => ?_⟩
  · rw [hd]
    simp
  · simp only [hd, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    have hpos : 0 < Real.sqrt (1 + a ^ 2) := Real.sqrt_pos.mpr (by positivity)
    refine ⟨s / Real.sqrt (1 + a ^ 2), ?_, ?_⟩
    · field_simp
    · intro y hy
      rw [← hy]
      field_simp

