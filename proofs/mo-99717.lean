import OMAStatements.S_mo_99717

theorem OMA.solution : type_of% @OMA.S_mo_99717.main := by
  intro K _
  exact ⟨{
    toFun := fun x => ⟨((x.1, x.2.1, x.2.1 * x.2.2.1, x.2.1 * x.2.2.2.1, x.2.1 * x.2.2.2.2),
        (x.2.2.1, x.2.2.2.1, x.2.2.2.2)), rfl, rfl, rfl⟩
    invFun := fun p => (p.1.1.1, p.1.1.2.1, p.1.2.1, p.1.2.2.1, p.1.2.2.2)
    left_inv := fun x => rfl
    right_inv := by
      rintro ⟨⟨⟨a, b, c, d, e⟩, ⟨u, v, w⟩⟩, h1, h2, h3⟩
      simp only at h1 h2 h3
      subst h1 h2 h3
      rfl }⟩
