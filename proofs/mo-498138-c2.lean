import OMAStatements.S_mo_498138_c2
import Mathlib

namespace LandauSmall
open OMA.S_mo_498138_c2

private lemma landau :
    (∀ x : ℕ, 1 ≤ x → ∃ y : ℕ, 1 ≤ y ∧ ∀ u v : ℕ, 1 ≤ u → 1 ≤ v → (x + y) * (x + y) + 1 ≠ (u + 1) * (v + 1)) ↔
      ∀ x : ℕ, ∃ n : ℕ, x ≤ n ∧ (n * n + 1).Prime := by
  constructor
  · intro h x
    obtain ⟨y, hy, hf⟩ := h (x + 1) (by omega)
    refine ⟨x + 1 + y, by omega, ?_⟩
    by_contra hp
    have h2 : 2 ≤ (x + 1 + y) * (x + 1 + y) + 1 := by nlinarith
    obtain ⟨m, hm, hm2, hmn⟩ := Nat.exists_dvd_of_not_prime2 h2 hp
    obtain ⟨k, hk⟩ := hm
    have hk2 : 2 ≤ k := by
      by_contra hk2
      interval_cases k <;> omega
    exact hf (m - 1) (k - 1) (by omega) (by omega) (by rw [Nat.sub_add_cancel (by omega), Nat.sub_add_cancel (by omega)]; exact hk)
  · intro h x hx
    obtain ⟨n, hn, hp⟩ := h (x + 1)
    refine ⟨n - x, by omega, fun u v hu hv he => ?_⟩
    rw [show x + (n - x) = n by omega] at he
    rcases hp.eq_one_or_self_of_dvd (u + 1) ⟨v + 1, he⟩ with h1 | h1
    · omega
    · rw [h1] at he
      have : (v + 1) = 1 := by
        have hpos := hp.pos
        nlinarith
      omega

private lemma powerful_iff (n : ℕ) (hn : 0 < n) : Powerful n ↔ ∃ b c : ℕ, n = b * b * c * c * c := by
  constructor
  · intro h
    let F := n.factorization
    let a : ℕ → ℕ := fun e => if Even e then e / 2 else (e - 3) / 2
    let d : ℕ → ℕ := fun e => if Even e then 0 else 1
    have he : ∀ p ∈ F.support, 2 * a (F p) + 3 * d (F p) = F p := by
      intro p hp
      have hpp := Nat.prime_of_mem_primeFactors hp
      have h1 : 1 ≤ F p := Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hp)
      have h2 : 2 ≤ F p := by
        have hd := h p hpp ((hpp.dvd_iff_one_le_factorization hn.ne').2 h1)
        exact (hpp.pow_dvd_iff_le_factorization hn.ne').1 hd
      simp only [a, d]
      split_ifs with hev
      · obtain ⟨r, hr⟩ := hev; omega
      · obtain ⟨r, hr⟩ := Nat.not_even_iff_odd.1 hev; omega
    refine ⟨F.prod fun p e => p ^ a e, F.prod fun p e => p ^ d e, ?_⟩
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn.ne']
    simp only [← Finsupp.prod_mul]
    refine Finset.prod_congr rfl fun p hp => ?_
    conv_lhs => rw [← he p hp]
    ring
  · rintro ⟨b, c, rfl⟩ p hp hd
    have hb : p ∣ b ∨ p ∣ c := by
      rcases (Nat.Prime.dvd_mul hp).1 hd with h | h
      · rcases (Nat.Prime.dvd_mul hp).1 h with h | h
        · rcases (Nat.Prime.dvd_mul hp).1 h with h | h
          · rcases (Nat.Prime.dvd_mul hp).1 h with h | h <;> tauto
          · tauto
        · tauto
      · tauto
    rcases hb with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k * k * c * c * c, by ring⟩
    · exact ⟨b * b * k * k * p * k, by ring⟩

private lemma es : (∀ a b c : ℕ, 0 < a → 0 < b → 0 < c → a * (a + 1) * (a + 2) ≠ b * b * c * c * c) ↔
      ∀ a : ℕ, 0 < a → ¬ Powerful (a * (a + 1) * (a + 2)) := by
  constructor
  · intro h a ha hp
    obtain ⟨b, c, he⟩ := (powerful_iff _ (by positivity)).1 hp
    have hpos : 0 < a * (a + 1) * (a + 2) := by positivity
    have hb : 0 < b := Nat.pos_of_ne_zero fun h0 => by simp [h0] at he; omega
    have hc : 0 < c := Nat.pos_of_ne_zero fun h0 => by simp [h0] at he; omega
    exact h a b c ha hb hc he
  · intro h a b c ha _ _ he
    exact h a ha ((powerful_iff _ (by positivity)).2 ⟨b, c, he⟩)

private lemma parity (n : ℕ) (hp : (n * n + 1).Prime) : n = 1 ∨ Even n := by
  rcases Nat.even_or_odd n with h | h
  · exact Or.inr h
  · left
    have h2 : 2 ∣ n * n + 1 := by
      obtain ⟨k, rfl⟩ := h
      exact ⟨2 * k * k + 2 * k + 1, by ring⟩
    rcases hp.eq_one_or_self_of_dvd 2 h2 with h3 | h3
    · omega
    · nlinarith

end LandauSmall

open LandauSmall in
theorem OMA.solution : type_of% @OMA.S_mo_498138_c2.main :=
  ⟨landau, powerful_iff, es, parity⟩
