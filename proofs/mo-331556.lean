import OMAStatements.S_mo_331556
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_331556.main := by
  intro E _ _ _ A B hAB
  refine ⟨?_, ?_, ?_⟩
  · intro x
    simp [NormedSpace.exp_zero]
  · intro t x
    have h := hasDerivAt_exp_smul_const' (𝕂 := ℝ) A t
    have h2 := (ContinuousLinearMap.apply ℝ E x).hasFDerivAt.comp_hasDerivAt t h
    exact h2
  · intro s t x
    have hc : Commute (t • A) (s • B) := ((Commute.smul_left hAB t).smul_right s)
    have := congrArg (fun T : E →L[ℝ] E => T x) hc.exp.eq
    simpa using this
