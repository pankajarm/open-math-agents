import OMAStatements.S_mo_209549
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_209549.main := by
  intro G X _ _ _ pi hmul hone
  refine ⟨fun g v => (pi g).norm_map v, fun g a u v => by simp, ?_, ?_⟩
  · intro g v
    rw [← hmul, inv_mul_cancel, hone]
  · intro g u v h
    exact (pi g).injective h
