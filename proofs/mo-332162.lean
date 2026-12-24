import OMAStatements.S_mo_332162

theorem OMA.solution : type_of% @OMA.S_mo_332162.main := by
  intro E _ A B H f
  constructor
  · rintro ⟨a, ha, b, hb, h⟩
    have e : f = (-a + b) + (f + a - b) := by abel
    rw [e]
    refine AddSubgroup.add_mem_sup ?_ h
    exact AddSubgroup.add_mem_sup (A.neg_mem ha) hb
  · intro hf
    obtain ⟨x, hx, h, hh, rfl⟩ := AddSubgroup.mem_sup.mp hf
    obtain ⟨a, ha, b, hb, rfl⟩ := AddSubgroup.mem_sup.mp hx
    refine ⟨-a, A.neg_mem ha, b, hb, ?_⟩
    have e : a + b + h + -a - b = h := by abel
    rw [e]; exact hh
