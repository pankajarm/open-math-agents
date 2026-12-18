import OMAStatements.S_mo_48572

open OMA.S_mo_48572

theorem OMA.solution : type_of% @OMA.S_mo_48572.main := by
  intro H _ _ _ M τ hII1 hGamma
  exfalso
  have hG := hGamma M le_rfl hII1.2.1 ∅ 1 one_pos
  obtain ⟨u, hu_mem, hu_unit, _, hu_tr, _⟩ := hG
  obtain ⟨z, hz⟩ := hII1.1 u hu_mem.2
  have hz0 : z = 0 := by
    have h1 : τ u = z := by
      rw [hz, map_smul, hII1.2.2.normalized, smul_eq_mul, mul_one]
    rw [← h1, hu_tr]
  have hu0 : u = 0 := by
    rw [hz, hz0, zero_smul]
  rw [hu0, star_zero, zero_mul] at hu_unit
  have h01 : (0 : ℂ) = 1 := by
    have := congr_arg τ hu_unit
    simpa [hII1.2.2.normalized] using this
  exact zero_ne_one h01
