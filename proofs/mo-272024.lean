import OMAStatements.S_mo_272024

theorem OMA.solution : type_of% @OMA.S_mo_272024.main := by
  intro r hr I J Q p
  obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := p
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [I]
  · simp only [J, Prod.neg_mk, Prod.mk.injEq]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> field_simp
  · simp only [I, J, Prod.neg_mk, Prod.mk.injEq]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> ring
  · simp only [I, Q]
    ring
  · simp only [J, Q]
    field_simp
    ring
