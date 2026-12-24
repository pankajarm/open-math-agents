import OMAStatements.S_mo_327137

theorem OMA.solution : type_of% @OMA.S_mo_327137.main := by
  intro K hK hKs
  rcases K.eq_empty_or_nonempty with hE | hne
  · refine ⟨0, by norm_num, fun z _ h => ?_⟩
    obtain ⟨w, hw, _⟩ := h id differentiableOn_id
    rw [hE] at hw
    exact absurd hw (Set.notMem_empty w)
  · obtain ⟨w0, hw0, hmax⟩ := hK.exists_isMaxOn hne continuous_norm.continuousOn
    refine ⟨‖w0‖, ?_, fun z _ h => ?_⟩
    · have := hKs hw0
      simpa [Metric.mem_ball, dist_zero_right] using this
    · obtain ⟨w, hw, hle⟩ := h id differentiableOn_id
      exact hle.trans (hmax hw)
