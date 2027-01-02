import OMAStatements.S_arxiv_2504_13783_c2

open OMA.S_arxiv_2504_13783_c2

private lemma step {a b c d : Nat} (h : outer a b c d) :
    a = 0 ∨ a < d := by
  rcases h with h0 | eq
  · exact Or.inl h0
  right
  apply Nat.lt_of_not_ge
  intro hd
  have hsq : d^2 ≤ a^2 := Nat.pow_le_pow_left hd 2
  have hcoef : 81*c^2 ≤ 135*c^2 := Nat.mul_le_mul_right _ (by decide)
  have hle : 81*c^2*d^2 ≤ 135*c^2*a^2 := Nat.mul_le_mul hcoef hsq
  omega

theorem OMA.solution : type_of% @OMA.S_arxiv_2504_13783_c2.main := by
  intro a b c d
  constructor
  · rintro ⟨ha, hc, hd, hb⟩
    have ea := step ha
    have ec := step hc
    have ed := step hd
    have eb : b = 0 := by
      unfold center at hb
      rcases Nat.mul_eq_zero.mp hb with h | h
      · exact h
      · omega
    omega
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    exact ⟨Or.inl rfl, Or.inl rfl, Or.inl rfl, Nat.zero_mul _⟩
