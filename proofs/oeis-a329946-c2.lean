import OMAStatements.S_oeis_a329946_c2
import Mathlib

open OMA.S_oeis_a329946_c2

namespace P_oeis_a329946_c2

theorem hop_succ (n j : ℕ) : hop n (j + 1) = hop n j + (n + (j + 1)) := by
  unfold hop
  rw [Finset.sum_range_succ]
  ring

theorem hop_two (n j : ℕ) : hop n j * 2 = 4 * n + 2 * j * n + j * j + j := by
  induction j with
  | zero => simp [hop]; ring
  | succ j ih =>
    rw [hop_succ]
    nlinarith [ih]

theorem hop_ge (n j : ℕ) (hn : 1 ≤ n) : 2 * n + j ≤ hop n j := by
  have h := hop_two n j
  nlinarith [h]

/-- closed form, convenient for evaluation -/
def hc (n j : ℕ) : ℕ := (4 * n + 2 * j * n + j * j + j) / 2

theorem hop_eq_hc (n j : ℕ) : hop n j = hc n j := by
  unfold hc
  rw [← hop_two]
  omega

theorem not_first_of_check (p : ℕ)
    (h : ∀ n < p + 1, ∀ j < p + 1, 1 ≤ n → hc n j = p → ∃ i < j, (hc n i).Prime) :
    ∀ n : ℕ, 1 ≤ n → ¬ FirstPrime n p := by
  intro n hn ⟨j, hj, _, hmin⟩
  have hge := hop_ge n j hn
  obtain ⟨i, hi, hpi⟩ := h n (by omega) j (by omega) hn (by rw [← hop_eq_hc]; exact hj)
  exact hmin i hi (by rw [hop_eq_hc]; exact hpi)

theorem hop3_not_prime (j : ℕ) : ¬ (hop 3 j).Prime := by
  have h := hop_two 3 j
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' j
  · have e : hop 3 (2 * m) = (2 * m + 3) * (m + 2) := by nlinarith [h]
    rw [e]
    exact Nat.not_prime_mul (by omega) (by omega)
  · have e : hop 3 (2 * m + 1) = (m + 2) * (2 * m + 5) := by nlinarith [h]
    rw [e]
    exact Nat.not_prime_mul (by omega) (by omega)

theorem term_mod (p : ℕ) (hp : IsTerm p) : p = 3 ∨ p % 6 = 5 := by
  obtain ⟨hpr, hno⟩ := hp
  have h2 : p ≠ 2 := by
    rintro rfl
    apply hno 1 le_rfl
    refine ⟨0, by decide, Nat.prime_two, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  have hge := hpr.two_le
  have hmod : p % 6 = 1 ∨ p % 6 = 5 ∨ p = 3 := by
    have h2' : ¬ 2 ∣ p := fun hd => h2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hpr).1 hd).symm
    by_cases h3 : 3 ∣ p
    · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hpr).1 h3).symm)
    · omega
  rcases hmod with h1 | h5 | h3
  · exfalso
    obtain ⟨k, hk⟩ : ∃ k, p = 6 * k + 1 := ⟨p / 6, by omega⟩
    have hk1 : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with rfl | h
      · simp at hk; omega
      · exact h
    apply hno (2 * k) (by omega)
    refine ⟨1, ?_, hpr, ?_⟩
    · rw [hk, hop_succ]; simp [hop]; ring
    · intro i hi
      have : i = 0 := by omega
      subst this
      have e : hop (2 * k) 0 = 2 * (2 * k) := by simp [hop]; ring
      rw [e]
      exact Nat.not_prime_mul (by omega) (by omega)
  · exact Or.inr h5
  · exact Or.inl h3

theorem is_first (n j p : ℕ) (hj : hop n j = p) (hp : p.Prime)
    (hmin : ∀ i < j, ¬ (hop n i).Prime) : FirstPrime n p := ⟨j, hj, hp, hmin⟩

end P_oeis_a329946_c2

open P_oeis_a329946_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a329946_c2.main := by
  refine ⟨?_, hop3_not_prime, term_mod, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n j
    have h := hop_two n j
    have h' : ((hop n j * 2 : ℕ) : ℤ) = ((4 * n + 2 * j * n + j * j + j : ℕ) : ℤ) := by rw [h]
    push_cast at h' ⊢
    linarith
  · exact ⟨Nat.prime_three, not_first_of_check 3 (by decide)⟩
  · exact ⟨by norm_num, not_first_of_check 5 (by decide)⟩
  · exact ⟨by norm_num, not_first_of_check 11 (by decide)⟩
  · exact ⟨by norm_num, not_first_of_check 17 (by decide)⟩
  · intro h
    exact h.2 1 le_rfl ⟨0, by decide, Nat.prime_two, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  · intro h
    refine h.2 2 (by norm_num) ⟨1, by decide, by norm_num, ?_⟩
    intro i hi
    have : i = 0 := by omega
    subst this
    decide
  · intro h
    refine h.2 4 (by norm_num) ⟨1, by decide, by norm_num, ?_⟩
    intro i hi
    have : i = 0 := by omega
    subst this
    decide
