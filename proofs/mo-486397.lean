import OMAStatements.S_mo_486397
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_486397.main := by
  intro G _ n
  refine ⟨inferInstance, ?_, rfl, ?_⟩
  · exact Subgroup.commutator_le_left _ _
  · rw [Subgroup.nilpotent_iff_lowerCentralSeries]
    refine ⟨n, ?_⟩
    have h := Subgroup.map_lowerCentralSeries (⊤ : Subgroup G)
      (QuotientGroup.mk' ((⊤ : Subgroup G).lowerCentralSeries n)) n
    rw [← MonoidHom.range_eq_map, QuotientGroup.range_mk'] at h
    rw [← h, eq_bot_iff, Subgroup.map_le_iff_le_comap]
    intro x hx
    simpa [Subgroup.mem_comap, QuotientGroup.eq_one_iff] using hx
