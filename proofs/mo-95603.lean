import OMAStatements.S_mo_95603

theorem OMA.solution : type_of% @OMA.S_mo_95603.main := by
  intro q t z hz hqt
  simp only
  refine ⟨fun n => ⟨by rw [inv_inv]; ring, ?_⟩, ?_⟩
  · intro h
    have h1 : (q - t) / ((n : ℝ) + 1) = 0 := by linarith
    rw [div_eq_zero_iff] at h1
    rcases h1 with h1 | h1
    · exact hqt (by linarith)
    · have : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      linarith
  · have h3 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (q - t)
    rw [mul_zero] at h3
    have h2 : Filter.Tendsto (fun n : ℕ => (q - t) / ((n : ℝ) + 1)) Filter.atTop (nhds 0) := by
      refine h3.congr (fun n => ?_)
      ring
    have := (tendsto_const_nhds (x := z + z⁻¹)).add h2
    simpa using this
