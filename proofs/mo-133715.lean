import OMAStatements.S_mo_133715
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_133715.main := by
  intro X _ _ A F x hF hb ⟨f, hfA, hfx, hlt⟩
  by_contra hx
  have h1 := hb f hfA x
  rw [hfx, norm_one] at h1
  rcases F.eq_empty_or_nonempty with hE | hne
  · rw [hE, Set.image_empty, Real.sSup_empty] at h1
    linarith
  · have hc : IsCompact ((fun w => ‖f w‖) '' F) :=
      hF.isCompact.image (continuous_norm.comp f.continuous)
    obtain ⟨y, hyF, hy⟩ := hc.sSup_mem (hne.image _)
    have hyx : y ≠ x := fun h => hx (h ▸ hyF)
    have := hlt y hyx
    simp only at hy
    linarith
