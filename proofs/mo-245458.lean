import OMAStatements.S_mo_245458
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_245458.main := by
  refine ⟨?_, ?_⟩
  · intro M _ K hK hne x _
    obtain ⟨z, hz, h⟩ := hK.exists_infDist_eq_dist hne x
    exact ⟨z, hz, h⟩
  · have hK : IsCompact ({-1, 1} : Set ℝ) := (Set.toFinite _).isCompact
    have h1 : Metric.infDist (0 : ℝ) ({-1, 1} : Set ℝ) = 1 := by
      rw [Metric.infDist_eq_iInf]
      apply le_antisymm
      · refine ciInf_le_of_le ⟨0, ?_⟩ ⟨1, by simp⟩ ?_
        · rintro _ ⟨y, rfl⟩; exact dist_nonneg
        · simp
      · have : Nonempty ({-1, 1} : Set ℝ) := ⟨⟨1, by simp⟩⟩
        refine le_ciInf ?_
        rintro ⟨y, hy⟩
        rcases hy with rfl | rfl <;> simp [Real.dist_eq]
    refine ⟨{-1, 1}, 0, hK, ⟨1, by simp⟩, by norm_num, -1, by simp, 1, by simp, by norm_num,
      ?_, ?_⟩ <;> rw [h1] <;> simp [Real.dist_eq]
