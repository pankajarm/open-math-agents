import OMAStatements.S_mo_381940

theorem OMA.solution : type_of% @OMA.S_mo_381940.main := by
  intro G F C _ _ _ p hs hp c
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro i j
      obtain ⟨x, rfl⟩ := hs i
      obtain ⟨y, rfl⟩ := hs j
      obtain ⟨g, hg⟩ := h x y
      exact ⟨g, by rw [← hp, hg]⟩
    · intro x y hx hy
      obtain ⟨g, hg⟩ := h x y
      refine ⟨g, ?_, hg⟩
      rw [← hx, ← hp, hg, hx, hy]
  · rintro ⟨h1, h2⟩ x y
    obtain ⟨g, hg⟩ := h1 (p x) c
    obtain ⟨h, hh⟩ := h1 (p y) c
    obtain ⟨k, -, hk⟩ := h2 (g • x) (h • y) (by rw [hp, hg]) (by rw [hp, hh])
    refine ⟨h⁻¹ * k * g, ?_⟩
    rw [mul_smul, mul_smul, hk, inv_smul_smul]
