import OMAStatements.S_mo_61950
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_61950.main := by
  refine ⟨inferInstance, inferInstance, ?_, ⟨fun f => ?_⟩, ⟨AlgHom.id ℝ ℂ⟩⟩
  · intro h
    obtain ⟨r, hr⟩ := h Complex.I
    have := congrArg Complex.im hr
    simp at this
  · have h1 : f Complex.I * f Complex.I = -1 := by
      rw [← map_mul, Complex.I_mul_I, map_neg, map_one]
    nlinarith [mul_self_nonneg (f Complex.I)]
