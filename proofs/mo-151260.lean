import OMAStatements.S_mo_151260
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_151260.main := by
  intro G _ h
  push Not at h
  obtain ⟨x, y, hxy⟩ := h
  refine ⟨Subgroup.zpowers x, ?_, ?_⟩
  · intro hb
    have hx : x ∈ Subgroup.zpowers x := Subgroup.mem_zpowers x
    rw [hb, Subgroup.mem_bot] at hx
    subst hx
    simp at hxy
  · intro ht
    have hy : y ∈ Subgroup.zpowers x := ht ▸ Subgroup.mem_top y
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hy
    subst hk
    exact hxy ((Commute.refl x).zpow_right k).eq
