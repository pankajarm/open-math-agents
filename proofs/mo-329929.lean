import OMAStatements.S_mo_329929
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_329929.main := by
  intro M hM
  refine ⟨fun x _ => (M + 1) * x, by simp, fun x y => ⟨?_, ?_, by simp⟩, ?_⟩
  · simpa using (hasDerivAt_id x).const_mul (M + 1)
  · exact hasDerivAt_const y _
  · rw [intervalIntegral.integral_const]
    rw [abs_of_pos (by linarith)]
    simp
