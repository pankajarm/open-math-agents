import OMAStatements.S_mo_440838

theorem OMA.solution : type_of% @OMA.S_mo_440838.main := by
  intro R _ I N hN
  have hbot : ∀ m, N ≤ m → ∀ y : R, y ∈ I ^ m → y = 0 := by
    intro m hm y hy
    have : y ∈ I ^ N := Ideal.pow_le_pow_right hm hy
    rw [hN] at this
    simpa using this
  refine ⟨fun x hx => ⟨x N, fun m => ?_, fun b hb => ?_⟩, fun v a ha => ?_⟩
  · rcases le_total m N with h | h
    · exact hx m N h
    · have := hbot N le_rfl _ (hx N m h)
      rw [show x N - x m = -(x m - x N) by ring, this, neg_zero]
      exact Submodule.zero_mem _
  · have := hbot N le_rfl _ (hb N)
    exact sub_eq_zero.mp this
  · have h1 : a ^ N ∈ I ^ N := Ideal.pow_mem_pow ha N
    have h2 : a ^ N = 0 := hbot N le_rfl _ h1
    have h3 : v a ^ N = 0 := by rw [← map_pow, h2, map_zero]
    exact eq_zero_of_pow_eq_zero h3
