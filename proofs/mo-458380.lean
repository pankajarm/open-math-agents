import OMAStatements.S_mo_458380

theorem OMA.solution : type_of% @OMA.S_mo_458380.main := by
  intro B _ g φ a b u v α β hu hv ha hb hφu hφv x y F
  have gu : g u ≠ 0 := (map_ne_zero g).mpr hu
  have gv : g v ≠ 0 := (map_ne_zero g).mpr hv
  have φu : φ u ≠ 0 := (map_ne_zero φ).mpr hu
  have φv : φ v ≠ 0 := (map_ne_zero φ).mpr hv
  have hα : α ≠ 0 := by rintro rfl; simp at hφu; exact hu hφu
  have hβ : β ≠ 0 := by rintro rfl; simp at hφv; exact hv hφv
  have ea : a = u / g u := by field_simp; exact ha
  have eb : b = v / g v := by field_simp; exact hb
  refine ⟨?_, ?_, ?_⟩
  · rw [map_div₀, map_div₀, ea, eb]
    constructor
    · rintro ⟨h1, h2⟩
      constructor
      · rw [div_eq_div_iff gu hu]; field_simp at h1; linear_combination h1
      · rw [div_eq_div_iff gv hv]; field_simp at h2; linear_combination h2
    · rintro ⟨h1, h2⟩
      rw [div_eq_div_iff gu hu] at h1
      rw [div_eq_div_iff gv hv] at h2
      constructor
      · field_simp; linear_combination h1
      · field_simp; linear_combination h2
  · rw [map_div₀, map_div₀, hφu, hφv]
    constructor <;> field_simp
  · simp only [Set.mem_ofPred_eq]
    rw [div_mul_cancel₀ x hu, div_mul_cancel₀ y hv]
