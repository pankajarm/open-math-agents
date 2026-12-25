import OMAStatements.S_mo_469822

theorem OMA.solution : type_of% @OMA.S_mo_469822.main := by
  intro p m _ I t ht
  constructor
  · intro h
    obtain ⟨i, hi⟩ := ht 1
    have := h i 0 1
    rw [hi] at this
    simp at this
    exact (ZMod.natCast_eq_zero_iff m p).mp this
  · intro h i x y
    rw [(ZMod.natCast_eq_zero_iff m p).mpr h]
    simp
