import OMAStatements.S_mo_262979
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_262979.main := by
  intro G L P Q G' L' P' _ _ _ _ _ _ _ r d e r' d' D D₀ D₁ hL hP hL' hinj hD0 hD1
  refine ⟨fun a l hl => ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · exact (hP (d l)).2 ⟨l, rfl⟩
  · rw [hD1, hl]; exact (hL' _).2 ⟨a, rfl⟩
  · intro m hm
    exact ⟨l - m, by rw [map_sub, hl, hm, sub_self], by rw [map_sub]⟩
  · constructor
    · rintro ⟨b, hb0, hb⟩
      obtain ⟨s, hs⟩ := (hL (l - b)).1 (by rw [map_sub, hb, sub_self])
      refine ⟨s, hinj ?_⟩
      rw [← hD0, hs, map_sub, hl, hb0, sub_zero]
    · rintro ⟨s, hs⟩
      refine ⟨l - r s, ?_, ?_⟩
      · rw [map_sub, hl, hD0, hs, sub_self]
      · rw [map_sub, (hL (r s)).2 ⟨s, rfl⟩, sub_zero]
  · intro p hp hp1
    obtain ⟨l, rfl⟩ := (hP p).1 hp
    rw [hD1] at hp1
    obtain ⟨a, ha⟩ := (hL' _).1 hp1
    exact ⟨a, l, ha.symm, rfl⟩
