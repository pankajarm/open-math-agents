import OMAStatements.S_mo_133928

theorem OMA.solution : type_of% @OMA.S_mo_133928.main := by
  intro G H _ _ f C D
  constructor
  · intro h x hx
    have := h 1 x (by simpa using hx)
    simpa using this
  · intro h x y hxy
    apply h
    show f (x⁻¹ * y) ∈ D
    simpa [map_mul, map_inv] using hxy
