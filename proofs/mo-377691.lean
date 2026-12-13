import OMAStatements.S_mo_377691
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_377691 in
theorem OMA.solution : type_of% @OMA.S_mo_377691.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold doldInvolution
    refine Continuous.prodMk ?_ ?_
    · exact continuous_pi fun i => continuous_star.comp ((continuous_apply i).comp continuous_fst)
    · exact Continuous.subtype_mk (continuous_neg.comp (continuous_subtype_val.comp continuous_snd)) _
  · rintro ⟨z, x⟩
    simp [doldInvolution]
  · rintro ⟨z, x⟩ h
    have h2 := congrArg (fun p => p.2.1) h
    simp only [doldInvolution] at h2
    have hx : x.1 = 0 := by
      have : (2 : ℂ) * x.1 = 0 := by linear_combination -h2
      simpa using this
    have := x.2
    rw [hx, norm_zero] at this
    exact zero_ne_one this
  · intro c z x
    funext i
    simp [doldInvolution]
