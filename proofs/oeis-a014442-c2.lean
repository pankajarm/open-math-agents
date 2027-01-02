import OMAStatements.S_oeis_a014442_c2
import Mathlib

/-! Proof of oeis-a014442-c2. Part (i) is the merged proof on upstream main (PR #13959, @Volkopat),
copied with the statement namespace renamed and its own import of Mathlib stripped; it is the lemma
`parent_main` below and nothing else here is taken from it. Part (iii) calls `parent_main` once, to
get one index i with a(i) = p, which it reduces mod p to a root below p; the copied block gives
that one root and no more. The rest is proved here: a prime factor of n^2 + 1 is 2 or is 1 mod 4
and the case 2 is excluded for n >= 2 because (n^2+1)/2 is then odd and exceeds 1 (part (ii)); two
distinct roots of -1 mod p in the range 1 to p-1 sum to p, because p divides (j-i)(j+i) and
0 < j-i < p (part (iv)); and therefore the index set of part (iii) is the pair {x, p-x}, whose two
members are distinct because p is odd.
-/

namespace A014442C2

open OMA.S_oeis_a014442_c2

/-- Part (i): the merged proof on upstream main, by @Volkopat (PR #13959), copied verbatim. -/
private theorem parent_main :
    ∀ p : ℕ, p.Prime → p % 4 = 1 →
      ∃ n : ℕ, 1 ≤ n ∧ p ∣ n ^ 2 + 1 ∧ ∀ q ∈ (n ^ 2 + 1).primeFactors, q ≤ p :=
  fun p hp h4 => by
  have := Fact.mk hp
  obtain ⟨y, hy⟩ := ZMod.exists_sq_eq_neg_one_iff.2 (by omega : p % 4 ≠ 3)
  have hd : p ∣ y.val ^ 2 + 1 := by rw [← ZMod.natCast_eq_zero_iff]; simp [sq, ← hy]
  have := y.val_lt
  refine ⟨y.val, Nat.pos_of_ne_zero fun h => hp.ne_one (by simpa [h] using hd), hd, fun q hq => ?_⟩
  obtain ⟨hqp, hqd, _⟩ := Nat.mem_primeFactors.1 hq
  by_contra! h
  have := Nat.le_of_dvd (by omega) (Nat.Coprime.mul_dvd_of_dvd_of_dvd ((Nat.coprime_primes hp hqp).2 h.ne) hd hqd)
  nlinarith

/-- For an index below `p`, divisibility by `p` already makes `p` the largest prime factor. -/
private lemma maximal_of_lt {p i : ℕ} (hp : p.Prime) (hi : i < p) (hd : p ∣ i ^ 2 + 1) :
    ∀ q ∈ (i ^ 2 + 1).primeFactors, q ≤ p := by
  intro q hq
  obtain ⟨hqp, hqd, _⟩ := Nat.mem_primeFactors.1 hq
  by_contra! h
  have hle := Nat.le_of_dvd (by positivity)
    (Nat.Coprime.mul_dvd_of_dvd_of_dvd ((Nat.coprime_primes hp hqp).2 h.ne) hd hqd)
  nlinarith [hp.two_le]

/-- A square root of `-1` in the range `1 ≤ x < p`, taken from the copied proof of part (i). -/
private lemma root_lt (p : ℕ) (hp : p.Prime) (h4 : p % 4 = 1) :
    ∃ x : ℕ, 1 ≤ x ∧ x < p ∧ p ∣ x ^ 2 + 1 := by
  obtain ⟨n, -, hnd, -⟩ := parent_main p hp h4
  have hmod : p ∣ (n % p) ^ 2 + 1 :=
    (Nat.modEq_zero_iff_dvd).1
      (((Nat.ModEq.pow 2 (Nat.mod_modEq n p)).add_right 1).trans
        ((Nat.modEq_zero_iff_dvd).2 hnd))
  refine ⟨n % p, ?_, Nat.mod_lt _ hp.pos, hmod⟩
  rcases Nat.eq_zero_or_pos (n % p) with h | h
  · exact absurd (Nat.dvd_one.1 (by simpa [h] using hmod)) hp.one_lt.ne'
  · exact h

/-- Kaltman's second sentence: two distinct indices below `p` with the same value sum to `p`. -/
private lemma pair_sum {p i j : ℕ} (hp : p.Prime) (hij : i ≠ j) (hi : 1 ≤ i) (hi' : i < p)
    (hj : 1 ≤ j) (hj' : j < p) (hdi : p ∣ i ^ 2 + 1) (hdj : p ∣ j ^ 2 + 1) : i + j = p := by
  wlog hlt : i < j generalizing i j
  · have := this (Ne.symm hij) hj hj' hi hi' hdj hdi (by omega)
    omega
  obtain ⟨d, rfl⟩ : ∃ d, j = i + d := ⟨j - i, by omega⟩
  have he : (i + d) ^ 2 + 1 - (i ^ 2 + 1) = d * (i + d + i) := by
    have h : (i + d) ^ 2 + 1 = d * (i + d + i) + (i ^ 2 + 1) := by ring
    omega
  have hsub : p ∣ d * (i + d + i) := he ▸ Nat.dvd_sub hdj hdi
  rcases (Nat.Prime.dvd_mul hp).1 hsub with h | h
  · have := Nat.le_of_dvd (by omega) h
    omega
  · obtain ⟨k, hk⟩ := h
    have hk1 : k = 1 := by
      rcases Nat.lt_or_ge k 2 with h2 | h2
      · have : k ≠ 0 := by rintro rfl; omega
        omega
      · exfalso; nlinarith
    rw [hk1, Nat.mul_one] at hk
    omega

/-- Kaltman's product congruence. -/
private lemma prod_mod {p i j : ℕ} (hp : p.Prime) (hsum : i + j = p) (hdi : p ∣ i ^ 2 + 1) :
    i * j % p = 1 := by
  have key : i * j + i ^ 2 = p * i := by rw [← hsum]; ring
  have m1 : i * j + i ^ 2 ≡ 0 [MOD p] := (Nat.modEq_zero_iff_dvd).2 ⟨i, key⟩
  have m2 : 1 + i ^ 2 ≡ 0 [MOD p] := (Nat.modEq_zero_iff_dvd).2 (by rwa [Nat.add_comm] at hdi)
  have h := Nat.ModEq.add_right_cancel' (i ^ 2) (m1.trans m2.symm)
  rwa [Nat.ModEq, Nat.mod_eq_of_lt hp.one_lt] at h

/-- `p - x` is a root whenever `x` is. -/
private lemma root_compl {p x : ℕ} (hx : x ≤ p) (hd : p ∣ x ^ 2 + 1) : p ∣ (p - x) ^ 2 + 1 := by
  have : ((p - x : ℕ) ^ 2 + 1 : ℤ) = (p - 2 * x) * p + (x ^ 2 + 1) := by
    push_cast [hx]; ring
  have hz : (p : ℤ) ∣ ((p - x : ℕ) ^ 2 + 1 : ℤ) := by
    rw [this]
    exact dvd_add (dvd_mul_left _ _) (by exact_mod_cast Int.natCast_dvd_natCast.2 hd)
  exact_mod_cast hz

/-- Part (iii): the index set is the pair of roots. -/
private lemma index_set {p x : ℕ} (hp : p.Prime) (h4 : p % 4 = 1) (hx1 : 1 ≤ x) (hx2 : x < p)
    (hxd : p ∣ x ^ 2 + 1) :
    {i : ℕ | 1 ≤ i ∧ i ≤ p ∧ p ∣ i ^ 2 + 1 ∧
        ∀ q ∈ (i ^ 2 + 1).primeFactors, q ≤ p} = {x, p - x} := by
  ext i
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨h1, h2, hd, -⟩
    have hip : i < p := by
      rcases h2.eq_or_lt with rfl | h
      · exact absurd (Nat.dvd_one.1 ((Nat.dvd_add_right (dvd_pow_self _ two_ne_zero)).1 hd))
          hp.one_lt.ne'
      · exact h
    by_cases hix : i = x
    · exact Or.inl hix
    · have := pair_sum hp hix h1 hip hx1 hx2 hd hxd
      exact Or.inr (by omega)
  · rintro (rfl | rfl)
    · exact ⟨hx1, hx2.le, hxd, maximal_of_lt hp hx2 hxd⟩
    · have hd := root_compl hx2.le hxd
      have hlt : p - x < p := by omega
      exact ⟨by omega, by omega, hd, maximal_of_lt hp hlt hd⟩

private theorem result :
    (∀ p : ℕ, p.Prime → p % 4 = 1 →
      ∃ n : ℕ, 1 ≤ n ∧ p ∣ n ^ 2 + 1 ∧ ∀ q ∈ (n ^ 2 + 1).primeFactors, q ≤ p) ∧
    (∀ n p : ℕ, 2 ≤ n → p.Prime → p ∣ n ^ 2 + 1 →
      (∀ q ∈ (n ^ 2 + 1).primeFactors, q ≤ p) → p % 4 = 1) ∧
    (∀ p : ℕ, p.Prime → p % 4 = 1 →
      {i : ℕ | 1 ≤ i ∧ i ≤ p ∧ p ∣ i ^ 2 + 1 ∧
        ∀ q ∈ (i ^ 2 + 1).primeFactors, q ≤ p}.ncard = 2) ∧
    (∀ p i j : ℕ, p.Prime → p % 4 = 1 → i ≠ j → 1 ≤ i → i < p → 1 ≤ j → j < p →
      p ∣ i ^ 2 + 1 → (∀ q ∈ (i ^ 2 + 1).primeFactors, q ≤ p) →
      p ∣ j ^ 2 + 1 → (∀ q ∈ (j ^ 2 + 1).primeFactors, q ≤ p) →
      i + j = p ∧ i * j % p = 1) := by
  refine ⟨parent_main, ?_, ?_, ?_⟩
  · intro n p hn hp hd hmax
    have hp2 : p ≠ 2 := by
      rintro rfl
      have h0 : (n ^ 2 + 1) % 2 = 0 := Nat.dvd_iff_mod_eq_zero.1 hd
      have hpm : n ^ 2 % 2 = (n % 2) ^ 2 % 2 := Nat.pow_mod n 2 2
      have hn2 : n % 2 = 1 := by
        rcases (by omega : n % 2 = 0 ∨ n % 2 = 1) with h | h
        · rw [h] at hpm; norm_num at hpm; omega
        · exact h
      obtain ⟨k, hk⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
      have hm : n ^ 2 + 1 = 2 * (2 * k ^ 2 + 2 * k + 1) := by subst hk; ring
      have hk1 : 1 ≤ k := by omega
      have hm1 : 2 * k ^ 2 + 2 * k + 1 ≠ 1 := by nlinarith
      have hq := Nat.minFac_prime hm1
      have hmd : (2 * k ^ 2 + 2 * k + 1) ∣ n ^ 2 + 1 := ⟨2, by rw [hm]; ring⟩
      have hqd : (2 * k ^ 2 + 2 * k + 1).minFac ∣ n ^ 2 + 1 := (Nat.minFac_dvd _).trans hmd
      have hle := hmax _ (Nat.mem_primeFactors.2 ⟨hq, hqd, by positivity⟩)
      have h2 : (2 * k ^ 2 + 2 * k + 1).minFac = 2 := by have := hq.two_le; omega
      have h2m := Nat.minFac_dvd (2 * k ^ 2 + 2 * k + 1)
      rw [h2] at h2m
      omega
    have hpodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
    have _inst := Fact.mk hp
    have hz : ((n : ZMod p)) ^ 2 + 1 = 0 := by
      have h : ((n ^ 2 + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff (n ^ 2 + 1) p).2 hd
      push_cast at h
      exact h
    have hsq : IsSquare (-1 : ZMod p) := ⟨(n : ZMod p), by linear_combination -hz⟩
    have := ZMod.exists_sq_eq_neg_one_iff.1 hsq
    omega
  · intro p hp h4
    obtain ⟨x, hx1, hx2, hxd⟩ := root_lt p hp h4
    rw [index_set hp h4 hx1 hx2 hxd]
    exact Set.ncard_pair (by omega)
  · intro p i j hp h4 hij hi hi' hj hj' hdi _ hdj _
    have hs := pair_sum hp hij hi hi' hj hj' hdi hdj
    exact ⟨hs, prod_mod hp hs hdi⟩

end A014442C2

theorem OMA.solution : type_of% @OMA.S_oeis_a014442_c2.main := A014442C2.result
