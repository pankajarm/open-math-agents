import OMAStatements.S_mo_68626

theorem OMA.solution : type_of% @OMA.S_mo_68626.main := by
  intro R _
  exact ⟨(IsLocalization.algEquiv (Submonoid.powers (Polynomial.X : Polynomial R))
    (Localization.Away (Polynomial.X : Polynomial R)) (LaurentPolynomial R)).toRingEquiv⟩
