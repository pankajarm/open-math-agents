import OMAStatements.S_mo_415081

namespace OMA.S_mo_415081.Sol4

theorem pm (x n : ℕ) : (x ^ (n + 1)) % 2 = x % 2 := by
  rw [Nat.pow_mod]
  rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [h]

end OMA.S_mo_415081.Sol4

open OMA.S_mo_415081.Sol4 in
theorem OMA.solution : type_of% @OMA.S_mo_415081.main := by
  intro a b c d ⟨h1, h2⟩ ⟨h3, h4⟩
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · omega
  · omega
  · simp only [mul_eq_zero]; tauto
  · rw [Nat.mul_mod, h2, h4, ← Nat.mul_mod]
  · simp only [pow_eq_zero_iff', ne_eq]; tauto
  · by_cases hb : b = 0
    · have hd : d = 0 := h3.mp hb
      simp [hb, hd]
    · have hd : d ≠ 0 := fun h => hb (h3.mpr h)
      obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
      obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
      rw [pm, pm, h2]
