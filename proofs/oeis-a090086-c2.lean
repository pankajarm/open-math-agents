import OMAStatements.S_oeis_a090086_c2
import Mathlib

/-!
Corrected edition of oeis-a090086. The four parts are proved from scratch below; the merged parent
proof proofs/oeis-a090086.lean, credited to @carterleffen, @mucoucah, @Dugongue, @ivillar and
@marcusbuffett, is not used and none of its argument is repeated. The mathematical content of parts
1 and 2 is the comment of Thomas Ordowski in the entry A090086 (Aug 08 and Aug 09 2018).
-/

namespace A090086C2Proof

open OMA.S_oeis_a090086_c2

/-- Membership in the defining set bounds the infimum. -/
private lemma inf_le_of {n m : ℕ} (h1 : 1 < m) (h2 : ¬ Nat.Prime m)
    (h3 : n ^ (m - 1) % m = 1) : a n ≤ m :=
  Nat.sInf_le ⟨h1, h2, h3⟩

/-- For n >= 3 the number n-1 is a Fermat witness of the trivial kind: n is 1 modulo n-1. -/
private lemma pow_pred (n : ℕ) (hn : 3 ≤ n) : n ^ (n - 2) % (n - 1) = 1 := by
  have hm : 1 < n - 1 := by omega
  have h1 : n % (n - 1) = 1 := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
    have e : k + 3 - 1 = k + 2 := by omega
    rw [e]
    have e2 : k + 3 = (k + 2) + 1 := by omega
    rw [e2, Nat.add_mod_left]
    exact Nat.mod_eq_of_lt (by omega)
  rw [Nat.pow_mod, h1, one_pow, Nat.mod_eq_of_lt hm]

/-- If x squared is 1 modulo m, every even power of x is 1 modulo m. -/
private lemma pow_even_of_sq {x m k : ℕ} (hm : 1 < m) (h : x ^ 2 % m = 1) :
    x ^ (2 * k) % m = 1 := by
  rw [pow_mul, Nat.pow_mod, h, one_pow, Nat.mod_eq_of_lt hm]

/-- For odd m > 1 the residues 1 and m-1 both give Fermat witnesses modulo m. -/
private lemma sieve_pow {n m : ℕ} (hodd : Odd m) (hm : 1 < m)
    (h : n % m = 1 ∨ n % m = m - 1) : n ^ (m - 1) % m = 1 := by
  rcases h with h | h
  · rw [Nat.pow_mod, h, one_pow, Nat.mod_eq_of_lt hm]
  · obtain ⟨k, hk⟩ : ∃ k, m - 1 = 2 * k := by
      obtain ⟨t, ht⟩ := hodd
      exact ⟨t, by omega⟩
    have hsq : (m - 1) ^ 2 % m = 1 := by
      obtain ⟨j, rfl⟩ : ∃ j, m = j + 2 := ⟨m - 2, by omega⟩
      have e : j + 2 - 1 = j + 1 := by omega
      rw [e]
      have e2 : (j + 1) ^ 2 = (j + 2) * j + 1 := by ring
      rw [e2, Nat.mul_add_mod]
      exact Nat.mod_eq_of_lt (by omega)
    have hx : (m - 1) ^ (m - 1) = (m - 1) ^ (2 * k) := congrArg (fun e => (m - 1) ^ e) hk
    calc n ^ (m - 1) % m = (n % m) ^ (m - 1) % m := Nat.pow_mod n (m - 1) m
      _ = (m - 1) ^ (m - 1) % m := by rw [h]
      _ = (m - 1) ^ (2 * k) % m := by rw [hx]
      _ = 1 := pow_even_of_sq hm hsq

/-- Part 1: a composite n-1 is a pseudoprime to base n. -/
private lemma part1 (n : ℕ) (hn : 3 ≤ n) (hc : ¬ Nat.Prime (n - 1)) :
    1 < n - 1 ∧ n ^ (n - 2) % (n - 1) = 1 ∧ a n ≤ n - 1 := by
  have h1 : 1 < n - 1 := by omega
  have h2 : n ^ (n - 2) % (n - 1) = 1 := pow_pred n hn
  refine ⟨h1, h2, inf_le_of h1 hc ?_⟩
  have e : n - 1 - 1 = n - 2 := by omega
  rw [e]
  exact h2

/-- Part 2: if a(n) exceeds n then n-1 is prime, and n is 3 or even. -/
private lemma part2 (n : ℕ) (hn : 3 ≤ n) (h : n < a n) :
    Nat.Prime (n - 1) ∧ (n = 3 ∨ 2 ∣ n) := by
  have hp : Nat.Prime (n - 1) := by
    by_contra hc
    have hle := (part1 n hn hc).2.2
    omega
  refine ⟨hp, ?_⟩
  by_cases he : 2 ∣ n
  · exact Or.inr he
  · left
    have hev : Even (n - 1) := by
      rcases Nat.even_or_odd n with h2 | h2
      · exact absurd h2.two_dvd he
      · obtain ⟨t, ht⟩ := h2
        exact ⟨t, by omega⟩
    have h2 := (Nat.Prime.even_iff hp).mp hev
    omega

/-- Part 3: an odd composite modulus m at most n with n congruent to 1 or -1 modulo m bounds a(n). -/
private lemma part3 (n m : ℕ) (hodd : Odd m) (hc : ¬ Nat.Prime m) (hm : 1 < m) (hmn : m ≤ n)
    (h : n % m = 1 ∨ n % m = m - 1) : a n ≤ m ∧ ¬ n < a n := by
  have hle : a n ≤ m := inf_le_of hm hc (sieve_pow hodd hm h)
  exact ⟨hle, by omega⟩

/-- Part 4: the least pseudoprime to base 8 is 9. -/
private lemma a_eight : a 8 = 9 := by
  have h9 : (9 : ℕ) ∈ {m : ℕ | 1 < m ∧ ¬ Nat.Prime m ∧ 8 ^ (m - 1) % m = 1} := by
    refine ⟨by norm_num, by norm_num, by norm_num⟩
  have hle : a 8 ≤ 9 := Nat.sInf_le h9
  have hmem : a 8 ∈ {m : ℕ | 1 < m ∧ ¬ Nat.Prime m ∧ 8 ^ (m - 1) % m = 1} :=
    Nat.sInf_mem ⟨9, h9⟩
  obtain ⟨h1, h2, h3⟩ := hmem
  have key : ∀ k : ℕ, 1 < k → k < 9 → ¬ Nat.Prime k → 8 ^ (k - 1) % k ≠ 1 := by
    intro k hk1 hk9 hkc
    interval_cases k
    · exact absurd (by norm_num : Nat.Prime 2) hkc
    · exact absurd (by norm_num : Nat.Prime 3) hkc
    · norm_num
    · exact absurd (by norm_num : Nat.Prime 5) hkc
    · norm_num
    · exact absurd (by norm_num : Nat.Prime 7) hkc
    · norm_num
  by_contra hne
  exact key (a 8) h1 (by omega) h2 h3

end A090086C2Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a090086_c2.main := by
  refine ⟨A090086C2Proof.part1, A090086C2Proof.part2, A090086C2Proof.part3,
    A090086C2Proof.a_eight, ?_, by norm_num⟩
  rw [A090086C2Proof.a_eight]
  norm_num
