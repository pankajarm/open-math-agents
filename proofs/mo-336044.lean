import OMAStatements.S_mo_336044

theorem OMA.solution : type_of% @OMA.S_mo_336044.main := by
  refine ⟨?_, ?_⟩
  · intro R S K _ _ _ u v
    refine ⟨?_, ?_⟩
    · intro x x' y y' hx hy
      have hA : u.r x * u.r x' = 1 := by rw [← u.mul, hx, u.one]
      have hB : v.r y * v.r y' = 1 := by rw [← v.mul, hy, v.one]
      grind
    · intro t ht
      obtain ⟨x, x', hxx, hrx⟩ := u.lift t ht
      refine ⟨x, x', 1, 1, hxx, by grind, ?_⟩
      rw [v.one, hrx]
      grind
  · intro A₁ A₂ A₃ B₀ B₁ B₂ B₃ C₀ C₁ C₂ _ _ _ _ _ _ a a' b₀ b₁ b₂ c₀ c₁ i j k p q r
      hk0 hrj hja hb2 hqb hcq hqsub hb1sub hb1b0 hp hqi hj hb2ex hc1ex x hx
    obtain ⟨t, ht⟩ := hb2ex (j x) (by rw [hb2, hx, hk0])
    obtain ⟨w, hw⟩ := hc1ex (q t) (by rw [hcq, ht, hrj])
    obtain ⟨y, hy⟩ := hp w
    obtain ⟨x₁, hx₁⟩ := hqi (t - b₀ y) (by rw [hqsub, hqb, hy, hw]; grind)
    exact ⟨x₁, hj _ _ (by rw [hja, hx₁, hb1sub, hb1b0, ht]; grind)⟩
