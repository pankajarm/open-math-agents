import OMAStatements.S_oeis_a241922_c2
import Mathlib

namespace F2A241922

open OMA.S_oeis_a241922_c2 ArithmeticFunction

/-- The predicate searched by the entry's program at n = m^2. -/
def S (m k : ℕ) : Prop := k < m ^ 2 ∧ cardFactors (m ^ 2 - k ^ 2) = 2

lemma sq_sub_sq_eq {m k : ℕ} (h : k ≤ m) : m ^ 2 - k ^ 2 = (m - k) * (m + k) := by
  obtain ⟨d, rfl⟩ : ∃ d, m = k + d := ⟨m - k, by omega⟩
  have e : k + d - k = d := by omega
  rw [e]
  apply Nat.sub_eq_of_eq_add
  ring

lemma S_lt {m k : ℕ} (h : S m k) : k < m := by
  by_contra hk
  push Not at hk
  have : m ^ 2 ≤ k ^ 2 := Nat.pow_le_pow_left hk 2
  have h0 : m ^ 2 - k ^ 2 = 0 := by omega
  have := h.2
  rw [h0, cardFactors_zero] at this
  omega

/-- The two cases of the comment. -/
lemma S_cases {m k : ℕ} (hm : 2 ≤ m) (h : S m k) :
    (k = m - 1 ∧ Nat.IsSemiprime (2 * m - 1)) ∨ ((m - k).Prime ∧ (m + k).Prime) := by
  have hk := S_lt h
  have h2 := h.2
  rw [sq_sub_sq_eq hk.le, cardFactors_mul (by omega) (by omega)] at h2
  have hpos : 0 < cardFactors (m + k) := cardFactors_pos_iff_one_lt.2 (by omega)
  rcases Nat.lt_or_ge (cardFactors (m - k)) 1 with h0 | h1
  · left
    have hz : cardFactors (m - k) = 0 := by omega
    rcases cardFactors_eq_zero_iff_eq_zero_or_one.1 hz with h' | h'
    · omega
    · refine ⟨by omega, by omega, ?_⟩
      rw [show 2 * m - 1 = m + k by omega]
      omega
  · right
    have e1 : cardFactors (m - k) = 1 := by omega
    have e2 : cardFactors (m + k) = 1 := by omega
    exact ⟨cardFactors_eq_one_iff_prime.1 e1, cardFactors_eq_one_iff_prime.1 e2⟩

lemma S_of_primes {m k : ℕ} (hk : k ≤ m) (hp : (m - k).Prime) (hq : (m + k).Prime) : S m k := by
  refine ⟨?_, ?_⟩
  · have h2 := hp.two_le
    have h3 : m ≤ m ^ 2 := by nlinarith
    omega
  · rw [sq_sub_sq_eq hk, cardFactors_mul hp.ne_zero hq.ne_zero, cardFactors_apply_prime hp,
      cardFactors_apply_prime hq]

lemma S_pred (m : ℕ) (hm : 2 ≤ m) : S m (m - 1) ↔ Nat.IsSemiprime (2 * m - 1) := by
  have e : m ^ 2 - (m - 1) ^ 2 = 2 * m - 1 := by
    rw [sq_sub_sq_eq (by omega)]
    rw [show m - (m - 1) = 1 by omega, one_mul]
    omega
  constructor
  · intro h
    refine ⟨by omega, ?_⟩
    rw [← e]
    exact h.2
  · intro h
    refine ⟨?_, ?_⟩
    · have : m - 1 < m := by omega
      have : m ≤ m ^ 2 := by nlinarith
      omega
    · rw [e]
      exact h.2

lemma goldbach_iff_S (m : ℕ) (hm : 2 ≤ m) : GoldbachAt m ↔ ∃ k, k + 2 ≤ m ∧ S m k := by
  constructor
  · rintro ⟨p, q, hp, hq, hpq⟩
    rcases le_total p q with hle | hle
    · refine ⟨m - p, ?_, ?_⟩
      · have := hp.two_le
        omega
      · apply S_of_primes (by omega)
        · rw [show m - (m - p) = p by omega]; exact hp
        · rw [show m + (m - p) = q by omega]; exact hq
    · refine ⟨m - q, ?_, ?_⟩
      · have := hq.two_le
        omega
      · apply S_of_primes (by omega)
        · rw [show m - (m - q) = q by omega]; exact hq
        · rw [show m + (m - q) = p by omega]; exact hp
  · rintro ⟨k, hk, hS⟩
    rcases S_cases hm hS with ⟨h1, _⟩ | ⟨hp, hq⟩
    · omega
    · exact ⟨m - k, m + k, hp, hq, by omega⟩

lemma a_sq (m : ℕ) (h : ∃ k, S m k) : ∃ k, S m k ∧ (∀ j < k, ¬ S m j) ∧ a (m ^ 2) = k ^ 2 := by
  classical
  have h' : ∃ k, k < m ^ 2 ∧ cardFactors (m ^ 2 - k ^ 2) = 2 := h
  refine ⟨Nat.find h', Nat.find_spec h', fun j hj => Nat.find_min h' hj, ?_⟩
  unfold a
  rw [dif_pos h']

lemma a_none (m : ℕ) (h : ¬ ∃ k, S m k) : a (m ^ 2) = 2 := by
  have h' : ¬ ∃ k, k < m ^ 2 ∧ cardFactors (m ^ 2 - k ^ 2) = 2 := h
  unfold a
  rw [dif_neg h']

lemma sq_ne_two (k : ℕ) : k ^ 2 ≠ 2 := by
  intro h
  rcases Nat.lt_or_ge k 2 with hk | hk
  · interval_cases k <;> simp at h
  · have : 4 ≤ k ^ 2 := by nlinarith
    omega

lemma sq_inj {a b : ℕ} (h : a ^ 2 = b ^ 2) : a = b :=
  Nat.pow_left_injective (by norm_num) h

lemma part_i (m : ℕ) (hm : 2 ≤ m) :
    GoldbachAt m ↔ (a (m ^ 2) ≠ 2 ∧ a (m ^ 2) ≠ (m - 1) ^ 2) := by
  rw [goldbach_iff_S m hm]
  constructor
  · rintro ⟨k, hk, hS⟩
    obtain ⟨k0, hS0, hmin, ha⟩ := a_sq m ⟨k, hS⟩
    have hk0 : k0 ≤ k := by
      by_contra hc
      exact hmin k (by omega) hS
    rw [ha]
    refine ⟨sq_ne_two k0, fun h => ?_⟩
    have := sq_inj h
    omega
  · rintro ⟨h2, h1⟩
    by_cases hex : ∃ k, S m k
    · obtain ⟨k0, hS0, _, ha⟩ := a_sq m hex
      rw [ha] at h1
      have hlt := S_lt hS0
      refine ⟨k0, ?_, hS0⟩
      by_contra hc
      apply h1
      rw [show k0 = m - 1 by omega]
    · exact absurd (a_none m hex) h2

lemma part_ii (m : ℕ) (hm : 2 ≤ m) :
    a (m ^ 2) = (m - 1) ^ 2 ↔ (¬ GoldbachAt m ∧ Nat.IsSemiprime (2 * m - 1)) := by
  constructor
  · intro h
    refine ⟨fun hg => ((part_i m hm).1 hg).2 h, ?_⟩
    by_cases hex : ∃ k, S m k
    · obtain ⟨k0, hS0, _, ha⟩ := a_sq m hex
      rw [ha] at h
      have : k0 = m - 1 := sq_inj h
      rw [← S_pred m hm, ← this]
      exact hS0
    · rw [a_none m hex] at h
      exact absurd h.symm (sq_ne_two _)
  · rintro ⟨hg, hs⟩
    have hS := (S_pred m hm).2 hs
    obtain ⟨k0, hS0, hmin, ha⟩ := a_sq m ⟨m - 1, hS⟩
    rw [ha]
    have hlt := S_lt hS0
    have : k0 = m - 1 := by
      by_contra hc
      exact hg ((goldbach_iff_S m hm).2 ⟨k0, by omega, hS0⟩)
    rw [this]

end F2A241922

theorem OMA.solution : type_of% @OMA.S_oeis_a241922_c2.main := by
  refine ⟨fun m hm => ⟨F2A241922.part_i m hm, F2A241922.part_ii m hm⟩, ?_⟩
  constructor
  · intro h m hm
    exact (F2A241922.part_i m hm).1 (h m hm)
  · intro h m hm
    exact (F2A241922.part_i m hm).2 (h m hm)
