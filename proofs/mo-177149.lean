import OMAStatements.S_mo_177149
import Mathlib
-- Credit: @pankajarm

theorem OMA.x203w7_proj_norm {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : E →L[ℝ] E) (hP : P.comp P = P) (h0 : P ≠ 0) : (1 : ℝ) ≤ ‖P‖ := by
  obtain ⟨x, hx⟩ : ∃ x, P x ≠ 0 := by
    by_contra h
    push Not at h
    exact h0 (ContinuousLinearMap.ext h)
  have hPP : P (P x) = P x := by
    have := congrArg (fun T : E →L[ℝ] E => T x) hP
    simpa using this
  have h1 : ‖P x‖ ≤ ‖P‖ * ‖P x‖ := by
    calc ‖P x‖ = ‖P (P x)‖ := by rw [hPP]
      _ ≤ ‖P‖ * ‖P x‖ := P.le_opNorm _
  have hpos : 0 < ‖P x‖ := norm_pos_iff.mpr hx
  nlinarith

theorem OMA.solution : type_of% @OMA.S_mo_177149.main := by
  intro E _ _
  refine ⟨fun P hP h0 => OMA.x203w7_proj_norm P hP h0, ?_, ?_⟩
  · intro P hP
    intro Q
    have hQ : Q.comp Q = Q := by
      ext x
      have := congrArg (fun T : E →L[ℝ] E => T x) hP
      simp only [ContinuousLinearMap.comp_apply] at this
      simp [Q, this]
    refine ⟨hQ, fun hne => OMA.x203w7_proj_norm Q hQ ?_⟩
    intro h
    apply hne
    have : ContinuousLinearMap.id ℝ E - P = 0 := h
    exact (sub_eq_zero.mp this).symm
  · intro P B hP ⟨m, hm⟩ hB
    exact (OMA.x203w7_proj_norm (P m) (hP m) hm).trans (hB m)
