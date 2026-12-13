import OMAStatements.S_mo_466919
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_466919.main := by
  intro p q hp hq hpq
  have hdiv : (p * q).divisors = {1, p, q, p * q} := by
    rw [Nat.divisors_mul, hp.divisors, hq.divisors]
    ext x
    simp only [Finset.mem_mul, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp
    · rintro (h | h | h | h) <;> subst x
      · exact ⟨1, Or.inl rfl, 1, Or.inl rfl, by simp⟩
      · exact ⟨p, Or.inr rfl, 1, Or.inl rfl, by simp⟩
      · exact ⟨1, Or.inl rfl, q, Or.inr rfl, by simp⟩
      · exact ⟨p, Or.inr rfl, q, Or.inr rfl, rfl⟩
  refine ⟨hdiv, ?_, ?_⟩
  · rw [hdiv]
    have h1p : 1 ≠ p := (Nat.Prime.one_lt hp).ne
    have h1q : 1 ≠ q := (Nat.Prime.one_lt hq).ne
    have hpq1 : 1 ≠ p * q := (Nat.one_lt_mul_iff.mpr ⟨hp.pos, hq.pos, Or.inl hp.one_lt⟩).ne
    have hp_pq : p ≠ p * q := by
      intro h
      have : p * 1 = p * q := by simpa using h
      exact h1q (Nat.eq_of_mul_eq_mul_left hp.pos this)
    have hq_pq : q ≠ p * q := by
      intro h
      have : 1 * q = p * q := by simpa using h
      exact h1p (Nat.eq_of_mul_eq_mul_right hq.pos this)
    rw [Finset.card_insert_of_notMem (by simp [h1p, h1q, hpq1]),
      Finset.card_insert_of_notMem (by simp [hpq, hp_pq]),
      Finset.card_insert_of_notMem (by simp [hq_pq]), Finset.card_singleton]
  · rw [Nat.totient_mul ((Nat.coprime_primes hp hq).mpr hpq), Nat.totient_prime hp,
      Nat.totient_prime hq]
