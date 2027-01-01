import OMAStatements.S_oeis_a337097_c2
import Mathlib

namespace Odd337097

open OMA.S_oeis_a337097_c2

/-- A product of two odd primes q ≤ q + 2s has one block expression, the block of length q. -/
lemma rep_eq (q s s' l' : ℕ) (hq : q.Prime) (hr : (q + 2 * s).Prime) (hl : 2 ≤ l')
    (h : blockSum s' l' = q * (q + 2 * s)) : s' = s ∧ l' = q := by
  unfold blockSum at h
  have hw : 2 ≤ 2 * s' + l' := by omega
  have hdvd : q ∣ l' * (2 * s' + l') := ⟨q + 2 * s, h⟩
  rcases (Nat.Prime.dvd_mul hq).mp hdvd with ⟨c, hc⟩ | ⟨c, hc⟩
  · -- l' = q * c, so c * w = q + 2s
    have hq0 : 0 < q := hq.pos
    have e : c * (2 * s' + l') = q + 2 * s := by
      apply Nat.eq_of_mul_eq_mul_left hq0
      rw [← h, hc]; ring
    rcases hr.eq_one_or_self_of_dvd c ⟨2 * s' + l', e.symm⟩ with h1 | h1
    · subst h1
      constructor <;> nlinarith
    · rw [h1] at e
      have : 2 * s' + l' = 1 := by
        have hpos : 0 < q + 2 * s := hr.pos
        nlinarith
      omega
  · -- w = q * c, so l' * c = q + 2s
    have hq0 : 0 < q := hq.pos
    have e : l' * c = q + 2 * s := by
      apply Nat.eq_of_mul_eq_mul_left hq0
      rw [show q * (l' * c) = l' * (q * c) by ring, ← hc, h]
    rcases hr.eq_one_or_self_of_dvd l' ⟨c, e.symm⟩ with h1 | h1
    · omega
    · rw [h1] at e
      have hc1 : c = 1 := by
        have hpos : 0 < q + 2 * s := hr.pos
        nlinarith
      subst hc1
      constructor <;> omega

lemma exists_allowed (hP : ∀ s : ℕ, 0 < s → ∀ B : ℕ, ∃ q, B < q ∧ q.Prime ∧ (q + 2 * s).Prime)
    (start : ℕ) (used : List ℕ) : ∃ len, Allowed start len used := by
  obtain ⟨q, hB, hq, hr⟩ : ∃ q, used.sum + 2 < q ∧ q.Prime ∧ (q + 2 * start).Prime := by
    rcases Nat.eq_zero_or_pos start with h0 | h0
    · obtain ⟨q, hq1, hq2⟩ := Nat.exists_infinite_primes (used.sum + 3)
      exact ⟨q, by omega, hq2, by rw [h0]; simpa using hq2⟩
    · exact hP start h0 _
  have hN : blockSum start q = q * (q + 2 * start) := by unfold blockSum; ring
  refine ⟨q, by omega, ?_, ?_⟩
  · intro hmem
    have h1 := List.le_sum_of_mem hmem
    have h2 : q ≤ blockSum start q := by
      rw [hN]; exact Nat.le_mul_of_pos_right q (by omega)
    omega
  · intro s l s' l' hl hl' e1 e2
    rw [hN] at e1 e2
    obtain ⟨a1, b1⟩ := rep_eq q start s l hq hr hl e1
    obtain ⟨a2, b2⟩ := rep_eq q start s' l' hq hr hl' e2
    exact ⟨a1.trans a2.symm, b1.trans b2.symm⟩

end Odd337097

theorem OMA.solution : type_of% @OMA.S_oeis_a337097_c2.main := by
  intro hP n
  exact Nat.sInf_mem (Odd337097.exists_allowed hP _ _)
