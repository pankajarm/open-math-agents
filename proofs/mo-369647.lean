import OMAStatements.S_mo_369647

theorem OMA.solution : type_of% @OMA.S_mo_369647.main := by
  intro R _ q μ L T x
  obtain ⟨a, b, c, d⟩ := x
  simp only [μ, L, T, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, Prod.fst_neg, Prod.snd_neg]
  constructor
  · rintro ⟨h1, h2⟩
    have ha : a = -q*d := by linear_combination h1
    have hc : c = -b := by linear_combination h2
    subst ha hc
    refine ⟨⟨(b, d), ⟨rfl, rfl, rfl, rfl⟩, ?_⟩, ?_, ?_, ?_, ?_⟩
    · rintro ⟨p1, p2⟩ ⟨h3, h4, h5, h6⟩
      simp only at h3 h4 h5 h6
      simp only [Prod.mk.injEq]
      exact ⟨h4.symm, h6.symm⟩
    all_goals ring
  · rintro ⟨⟨⟨p1, p2⟩, ⟨h3, h4, h5, h6⟩, -⟩, -⟩
    simp only at h3 h4 h5 h6
    subst h3 h4 h5 h6
    constructor <;> ring
