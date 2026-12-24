import OMAStatements.S_mo_335882

theorem OMA.solution : type_of% @OMA.S_mo_335882.main := by
  intro a b
  refine ⟨fun z u => Equiv.addRight (a*z^2*u^2), fun w x => Equiv.addRight (-b*w^2*x^2), ?_, ?_⟩
  · intro z; simp
  · intro z hz u v
    simp only [Equiv.coe_addRight]
    field_simp
    ring
