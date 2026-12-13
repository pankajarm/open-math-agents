import OMAStatements.S_mo_268889

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_268889.main := by
  refine ⟨fun S hS => hS.measure_zero _, fun Y hY => ?_⟩
  have key : ∀ a b : ℝ, a < b → ¬ Set.Ioo a b ⊆ Y := by
    intro a b hab hsub
    have h1 := Cardinal.mk_le_mk_of_subset hsub
    rw [Cardinal.mk_Ioo_real hab] at h1
    exact absurd (lt_of_le_of_lt h1 hY) (lt_irrefl _)
  refine ⟨key, ?_⟩
  by_contra h
  obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr h
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hx
  obtain ⟨ε, hε, hball⟩ := hx
  rw [Real.ball_eq_Ioo] at hball
  exact key _ _ (by linarith) hball
