import OMAStatements.S_mo_133135
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_133135.main := by
  intro X A B C a b c d t hsurj hbil ht hd
  have hA : ∀ x, A x = 0 := by
    by_contra hcon
    push_neg at hcon
    obtain ⟨x0, hx0⟩ := hcon
    have hBx0 : B x0 = 0 := by
      have h0 := (hbil x0 x0).1
      have h2 : A x0 * B x0 = 0 := by linarith
      rcases mul_eq_zero.mp h2 with h | h
      · exact absurd h hx0
      · exact h
    have hB : ∀ y, B y = 0 := by
      intro y
      have h0 := (hbil x0 y).1
      rw [hBx0, mul_zero, add_zero] at h0
      rcases mul_eq_zero.mp h0 with h | h
      · exact absurd h hx0
      · exact h
    have hCx0 : C x0 = 0 := by
      have h0 := (hbil x0 x0).2
      have h2 : A x0 * C x0 = 0 := by linarith
      rcases mul_eq_zero.mp h2 with h | h
      · exact absurd h hx0
      · exact h
    have hC : ∀ y, C y = 0 := by
      intro y
      have h0 := (hbil x0 y).2
      rw [hCx0, mul_zero, add_zero] at h0
      rcases mul_eq_zero.mp h0 with h | h
      · exact absurd h hx0
      · exact h
    obtain ⟨n, x, h1, h2, h3⟩ := hsurj 0 1 0
    obtain ⟨m, y, g1, g2, g3⟩ := hsurj 0 0 1
    rw [hB] at h2 g2
    rw [hC] at g3
    simp only [add_zero] at h2 g2 g3
    have hm : m ≠ 0 := by rintro rfl; simp at g3
    have hb : b = 0 := by
      rcases mul_eq_zero.mp g2 with h | h
      · exact absurd h hm
      · exact h
    rw [hb, mul_zero] at h2
    omega
  obtain ⟨n, x, h1, -, -⟩ := hsurj 1 0 0
  rw [hA] at h1
  simp only [add_zero] at h1
  have ha' : a = 1 ∨ a = -1 := by
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp h1 with ⟨-, h⟩ | ⟨-, h⟩
    · exact Or.inl h
    · exact Or.inr h
  refine ⟨hA, ha', ?_⟩
  rcases ha' with h | h <;> subst h <;> omega
