import OMAStatements.S_mo_345222

theorem OMA.solution : type_of% @OMA.S_mo_345222.main := by
  intro A B C D E R zB zC add neg j j' p c c' q unitD unitE subD subE
    h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16
  refine ⟨fun a e => ⟨fun h => ?_, ?_⟩, fun b => ⟨?_, ?_⟩⟩
  · have hpe : p a = c' e := h9 _ _ h
    have hja : j a = zC := by rw [← h1, hpe, h4]
    obtain ⟨d, hd⟩ := h2 a hja
    have hq : c' (q d) = c' e := by rw [h10, hd, hpe]
    have hsub : c' (subE (q d) e) = zB := by rw [h15, hq, h8]
    obtain ⟨r, hr⟩ := h11 _ hsub
    refine ⟨subD d (unitD r), ?_, ?_⟩
    · rw [h13, hd]
    · rw [h14, h12, ← hr, h16]
  · rintro ⟨d, rfl, rfl⟩
    rw [← h10, h8]
  · rintro ⟨a, ha⟩
    obtain ⟨e, he⟩ := h3 _ (h6 a b ha)
    exact ⟨a, e, by rw [he, h7]⟩
  · rintro ⟨a, e, rfl⟩
    exact ⟨a, h5 a e⟩
