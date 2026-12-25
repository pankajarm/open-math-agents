import OMAStatements.S_mo_373856

theorem OMA.solution : type_of% @OMA.S_mo_373856.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G H1 H2 _ _ _ _ _ _ red1 red2 h1 h2
    have a1 := Subgroup.card_dvd_of_injective red1 h1
    have a2 := Subgroup.card_dvd_of_injective red2 h2
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at a1 a2
    exact Nat.dvd_gcd a1 a2
  · intro G H1 H2 _ _ _ _ _ _ red1 red2 P l h1 h2 hl hP hg
    have a1 := Subgroup.card_dvd_of_injective red1 h1
    have a2 := Subgroup.card_dvd_of_injective red2 h2
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at a1 a2
    have hd : Fintype.card G ∣ l := hg ▸ Nat.dvd_gcd a1 a2
    have hd2 : l ∣ Fintype.card G := hP ▸ orderOf_dvd_card
    have hc : Fintype.card G = l := Nat.dvd_antisymm hd hd2
    refine ⟨hc, ?_⟩
    have htop : Subgroup.zpowers P = ⊤ := by
      apply Subgroup.eq_top_of_card_eq
      rw [Nat.card_zpowers, hP, Nat.card_eq_fintype_card, hc]
    intro Q
    rw [htop]; exact Subgroup.mem_top Q
  · intro K M _ _ _ _ _ _ _ _
    have hm := Module.finrank_mul_finrank ℚ K M
    have hdvd : Module.finrank ℚ K ∣ Module.finrank ℚ M := ⟨_, hm.symm⟩
    exact ⟨hdvd, fun hlt => Nat.eq_zero_of_dvd_of_lt hdvd hlt⟩
  · intro R G H _ _ _ _ _ red hred x r
    rw [← map_smul]
    constructor
    · intro h; rw [h, map_zero]
    · intro h; exact hred (by rw [h, map_zero])
