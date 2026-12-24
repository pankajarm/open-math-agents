import OMAStatements.S_mo_480042

theorem OMA.solution : type_of% @OMA.S_mo_480042.main := by
  intro ε hε x
  have h : ε = 1 ∨ ε = -1 := by
    have : (ε - 1) * (ε + 1) = 0 := by ring_nf; linarith
    rcases mul_eq_zero.mp this with h | h
    · left; linarith
    · right; linarith
  rcases h with rfl | rfl
  · constructor
    · constructor
      · rintro ⟨h1, h2⟩
        have : x = 0 := by linarith
        subst this; exact absurd (dvd_refl _) h2
      · rintro ⟨h1, _⟩; norm_num at h1
    · constructor
      · rintro ⟨_, h2⟩
        refine ⟨rfl, ?_⟩
        norm_num at h2
        omega
      · rintro ⟨_, h2⟩
        refine ⟨by ring, ?_⟩
        norm_num
        omega
  · constructor
    · constructor
      · rintro ⟨_, h2⟩
        refine ⟨rfl, ?_⟩
        norm_num at h2
        omega
      · rintro ⟨_, h2⟩
        refine ⟨by ring, ?_⟩
        norm_num
        omega
    · constructor
      · rintro ⟨h1, h2⟩
        have : x = 0 := by linarith
        subst this; exact absurd (dvd_refl _) h2
      · rintro ⟨h1, _⟩; norm_num at h1
