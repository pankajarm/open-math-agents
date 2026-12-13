import OMAStatements.S_mo_297253
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_297253

theorem cex_hl : SatisfiesHardLefschetz ((0 : ℝ), (1 : ℝ)) := by
  refine ⟨Function.bijective_id, ?_⟩
  have h : (fun c : ℂ => (((inter ((0 : ℝ), (1 : ℝ)) ((0 : ℝ), (1 : ℝ)) : ℝ)) : ℂ) * c)
      = fun c => (-1 : ℂ) * c := by
    funext c; simp [inter]
  unfold cupDeg2
  rw [h]
  refine ⟨fun a b hab => by simpa using hab, fun c => ⟨-c, by ring⟩⟩

end OMA.S_mo_297253

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_297253.main) := by
  intro h
  have hp := h ((0 : ℝ), (1 : ℝ)) ⟨0, 1, le_refl _, zero_le_one, by norm_num⟩
    (by simp) OMA.S_mo_297253.cex_hl
  have := hp.1
  simp [OMA.S_mo_297253.inter] at this
  linarith
