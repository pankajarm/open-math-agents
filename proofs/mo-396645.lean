import OMAStatements.S_mo_396645
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_396645.main := by
  intro z hz t
  have h1 : (z - (t : ℂ)).im = z.im := by simp
  have h2 : |(z - (t : ℂ)).im| ≤ ‖z - (t : ℂ)‖ := Complex.abs_im_le_norm _
  rw [h1, abs_of_pos hz] at h2
  refine ⟨h2, fun h0 => ?_⟩
  rw [h0, norm_zero] at h2
  linarith
