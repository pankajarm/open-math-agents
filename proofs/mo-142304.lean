import OMAStatements.S_mo_142304
import Mathlib
-- Credit: @pankajarm

open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_142304.main := by
  intro C _ _ S hS hg B
  refine ⟨fun a b h => (cancel_epi S.g).1 h, fun k => ⟨fun hk => ?_, ?_⟩⟩
  · exact ⟨hS.desc k hk, hS.g_desc k hk⟩
  · rintro ⟨h, rfl⟩
    rw [← Category.assoc, S.zero, zero_comp]
