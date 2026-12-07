import OMAStatements.S_oeis_a076635
import Mathlib

theorem OMA.W297.b1 : ∀ m : ℕ, OMA.S_oeis_a076635.b 1 (3 * m + 2) = 1 ∧
    OMA.S_oeis_a076635.b 1 (3 * m + 3) = 0 ∧ OMA.S_oeis_a076635.b 1 (3 * m + 4) = -1 := by
  intro m
  induction m with
  | zero =>
    have h2 : OMA.S_oeis_a076635.b 1 2 = 1 := by simp [OMA.S_oeis_a076635.b]
    have h1 : OMA.S_oeis_a076635.b 1 1 = 1 := by simp [OMA.S_oeis_a076635.b]
    have h3 : OMA.S_oeis_a076635.b 1 3 = 0 := by
      rw [OMA.S_oeis_a076635.b] <;> try omega
      simp [h2, h1]
    have h4 : OMA.S_oeis_a076635.b 1 4 = -1 := by
      rw [OMA.S_oeis_a076635.b] <;> try omega
      simp [h2, h3]
    exact ⟨h2, h3, h4⟩
  | succ m ih =>
    obtain ⟨h2, h3, h4⟩ := ih
    have e5 : OMA.S_oeis_a076635.b 1 (3 * (m + 1) + 2) = 1 := by
      rw [show 3 * (m + 1) + 2 = (3 * m + 4) + 1 by ring, OMA.S_oeis_a076635.b] <;> try omega
      simp [h4, h3]
    have e6 : OMA.S_oeis_a076635.b 1 (3 * (m + 1) + 3) = 0 := by
      rw [show 3 * (m + 1) + 3 = (3 * m + 5) + 1 by ring, OMA.S_oeis_a076635.b] <;> try omega
      have : 3 * m + 5 = 3 * (m + 1) + 2 := by ring
      have h4' : 3 * (m + 1) + 1 = 3 * m + 4 := by ring
      simp [this, h4', e5, h4]
    have e7 : OMA.S_oeis_a076635.b 1 (3 * (m + 1) + 4) = -1 := by
      rw [show 3 * (m + 1) + 4 = (3 * m + 6) + 1 by ring, OMA.S_oeis_a076635.b] <;> try omega
      have : 3 * m + 6 = 3 * (m + 1) + 3 := by ring
      have h' : 3 * m + 6 - 1 = 3 * (m + 1) + 2 := by omega
      simp [this, e5, e6]
    exact ⟨e5, e6, e7⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a076635.main) := by
  intro h
  obtain ⟨⟨A, hA⟩, -⟩ := h 1 one_pos
  have := hA (3 * A + 3) (by omega)
  rw [(OMA.W297.b1 A).2.1] at this
  exact lt_irrefl _ this
