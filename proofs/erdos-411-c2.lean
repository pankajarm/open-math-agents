import OMAStatements.S_erdos_411_c2
import Mathlib

/-!
Proof. For odd p, phi(2^(m+1) p) = 2^m phi(p), so g(2^(m+1) p) = 2^m (2p + phi(p)). On Cambie's
list g acts as 2 -> 3 -> 2 (doubling), 5 -> 7 -> 5 (doubling), 35 -> 47 -> 35 (doubling), so the
list is g-invariant and g(g(x)) = 2x there. Orbits of positive n increase strictly, so r = 2 is
forced. For x > 2, phi(x) is even, so odd x > 2 stays odd under g: orbits of odd n and of 2 are
odd from the second step on, while 2 g_k(n) is even.
-/

open Filter

namespace E411G3

open OMA.S_erdos_411_c2

theorem tot_odd (m p : ℕ) (hp : Odd p) :
    Nat.totient (2 ^ (m + 1) * p) = 2 ^ m * Nat.totient p := by
  have hc : Nat.Coprime (2 ^ (m + 1)) p :=
    Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 hp.not_two_dvd_nat)
  rw [Nat.totient_mul hc, Nat.totient_prime_pow_succ Nat.prime_two]
  ring

theorem g_odd (m p : ℕ) (hp : Odd p) :
    g (2 ^ (m + 1) * p) = 2 ^ m * (2 * p + Nat.totient p) := by
  unfold g
  rw [tot_odd m p hp]
  ring

theorem g_two (m : ℕ) : g (2 ^ (m + 1) * 2) = 2 ^ (m + 1) * 3 := by
  unfold g
  have h : 2 ^ (m + 1) * 2 = 2 ^ (m + 1 + 1) := by ring
  rw [h, Nat.totient_prime_pow_succ Nat.prime_two]
  ring

theorem step (x : ℕ) (hx : Cambie x) : Cambie (g x) ∧ g (g x) = 2 * x := by
  obtain ⟨l, p, hl, hp, rfl⟩ := hx
  obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := ⟨l - 1, by omega⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [g_two]
    refine ⟨⟨m + 1, 3, by omega, by decide, rfl⟩, ?_⟩
    rw [g_odd m 3 (by decide), show Nat.totient 3 = 2 by decide]
    ring
  · rw [g_odd m 3 (by decide), show Nat.totient 3 = 2 by decide]
    have h : 2 ^ m * (2 * 3 + 2) = 2 ^ (m + 1 + 1) * 2 := by ring
    rw [h]
    refine ⟨⟨m + 2, 2, by omega, by decide, rfl⟩, ?_⟩
    rw [g_two]
    ring
  · rw [g_odd m 5 (by decide), show Nat.totient 5 = 4 by decide]
    have h : 2 ^ m * (2 * 5 + 4) = 2 ^ (m + 1) * 7 := by ring
    rw [h]
    refine ⟨⟨m + 1, 7, by omega, by decide, rfl⟩, ?_⟩
    rw [g_odd m 7 (by decide), show Nat.totient 7 = 6 by decide]
    ring
  · rw [g_odd m 7 (by decide), show Nat.totient 7 = 6 by decide]
    have h : 2 ^ m * (2 * 7 + 6) = 2 ^ (m + 1 + 1) * 5 := by ring
    rw [h]
    refine ⟨⟨m + 2, 5, by omega, by decide, rfl⟩, ?_⟩
    rw [g_odd (m + 1) 5 (by decide), show Nat.totient 5 = 4 by decide]
    ring
  · rw [g_odd m 35 (by decide), show Nat.totient 35 = 24 by decide]
    have h : 2 ^ m * (2 * 35 + 24) = 2 ^ (m + 1) * 47 := by ring
    rw [h]
    refine ⟨⟨m + 1, 47, by omega, by decide, rfl⟩, ?_⟩
    rw [g_odd m 47 (by decide), show Nat.totient 47 = 46 by decide]
    ring
  · rw [g_odd m 47 (by decide), show Nat.totient 47 = 46 by decide]
    have h : 2 ^ m * (2 * 47 + 46) = 2 ^ (m + 1 + 1) * 35 := by ring
    rw [h]
    refine ⟨⟨m + 2, 35, by omega, by decide, rfl⟩, ?_⟩
    rw [g_odd (m + 1) 35 (by decide), show Nat.totient 35 = 24 by decide]
    ring

theorem le_g (x : ℕ) : x ≤ g x := Nat.le_add_right x _

theorem lt_g (x : ℕ) (hx : 0 < x) : x < g x := by
  unfold g
  have := Nat.totient_pos.2 hx
  omega

theorem part_one (n : ℕ) (hj : ∃ j, Cambie (g^[j] n)) (r : ℕ) :
    (∀ᶠ k in atTop, g^[k + r] n = 2 * g^[k] n) ↔ r = 2 := by
  obtain ⟨j, hj⟩ := hj
  have hinv : ∀ i, Cambie (g^[i + j] n) := by
    intro i
    induction i with
    | zero => simpa using hj
    | succ i ih =>
      rw [show i + 1 + j = (i + j) + 1 by ring, Function.iterate_succ_apply']
      exact (step _ ih).1
  have h2 : ∀ k, j ≤ k → g^[k + 2] n = 2 * g^[k] n := by
    intro k hk
    obtain ⟨i, rfl⟩ : ∃ i, k = i + j := ⟨k - j, by omega⟩
    rw [show i + j + 2 = (i + j) + 1 + 1 by ring, Function.iterate_succ_apply',
      Function.iterate_succ_apply']
    exact (step _ (hinv i)).2
  have hn : n ≠ 0 := by
    rintro rfl
    have hfix : g^[j] 0 = 0 := Function.iterate_fixed (by simp [g]) j
    rw [hfix] at hj
    obtain ⟨l, p, _, hp, hz⟩ := hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    have : 0 < 2 ^ l * p := by
      apply Nat.mul_pos (by positivity)
      omega
    omega
  have hpos : ∀ a, 0 < g^[a] n := by
    intro a
    induction a with
    | zero => simpa using Nat.pos_of_ne_zero hn
    | succ a ih =>
      rw [Function.iterate_succ_apply']
      exact lt_of_lt_of_le ih (le_g _)
  have hmono : StrictMono (fun a => g^[a] n) := by
    apply strictMono_nat_of_lt_succ
    intro a
    simp only [Function.iterate_succ_apply']
    exact lt_g _ (hpos a)
  constructor
  · intro h
    obtain ⟨k, hk1, hk2⟩ := (h.and (eventually_ge_atTop j)).exists
    have he : g^[k + r] n = g^[k + 2] n := by rw [hk1, h2 k hk2]
    have := hmono.injective he
    omega
  · rintro rfl
    filter_upwards [eventually_ge_atTop j] with k hk
    exact h2 k hk

theorem part_two (n r : ℕ) (hn : 1 ≤ n) (hodd : Odd n ∨ n = 2) :
    ¬ ∀ᶠ k in atTop, g^[k + r] n = 2 * g^[k] n := by
  have hP : ∀ x, Odd x ∧ 3 ≤ x → Odd (g x) ∧ 3 ≤ g x := by
    intro x hx
    obtain ⟨hxo, hx3⟩ := hx
    have he : Even (Nat.totient x) := Nat.totient_even (by omega)
    refine ⟨?_, le_trans hx3 (le_g x)⟩
    unfold g
    exact hxo.add_even he
  have h0 : Odd (g^[2] n) ∧ 3 ≤ g^[2] n := by
    rcases hodd with ho | rfl
    · by_cases h1 : n = 1
      · subst h1
        decide
      · have h3 : Odd n ∧ 3 ≤ n := by
          refine ⟨ho, ?_⟩
          obtain ⟨t, ht⟩ := ho
          omega
        simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
        exact hP _ (hP _ h3)
    · decide
  have hall : ∀ i, Odd (g^[i + 2] n) ∧ 3 ≤ g^[i + 2] n := by
    intro i
    induction i with
    | zero => simpa using h0
    | succ i ih =>
      rw [show i + 1 + 2 = (i + 2) + 1 by ring, Function.iterate_succ_apply']
      exact hP _ ih
  intro h
  obtain ⟨k, hk1, hk2⟩ := (h.and (eventually_ge_atTop 2)).exists
  obtain ⟨i, hi⟩ : ∃ i, k + r = i + 2 := ⟨k + r - 2, by omega⟩
  have ho := (hall i).1
  rw [← hi, hk1] at ho
  obtain ⟨t, ht⟩ := ho
  omega

end E411G3

theorem OMA.solution : type_of% @OMA.S_erdos_411_c2.main :=
  ⟨E411G3.part_one, E411G3.part_two⟩
