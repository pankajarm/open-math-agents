import OMAStatements.S_mo_324533

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_324533.main := by
  intro M _ _ μ _ Φ hΦ G₀ hG₀ hfin hsub U hU hne hUsub
  have h1 : μ (Φ '' G₀) = μ G₀ := by
    have := hΦ.measure_preimage_equiv (Φ '' G₀)
    rw [Φ.preimage_image] at this
    exact this.symm
  have h2 : μ (Φ '' G₀ \ G₀) = 0 := by
    rw [measure_sdiff hsub hG₀.nullMeasurableSet hfin.ne, h1, tsub_self]
  have h3 : μ U = 0 := measure_mono_null hUsub h2
  exact hU.measure_ne_zero μ hne h3
