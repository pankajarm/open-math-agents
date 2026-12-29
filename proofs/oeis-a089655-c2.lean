import OMAStatements.S_oeis_a089655_c2
import Mathlib

namespace OMA.P_oeis_a089655_c2

open OMA.S_oeis_a089655_c2 Finset

/-- The quotient (n^(2k)-1)/(n^2-1). -/
def G (n k : ℕ) : ℕ := ∑ i ∈ range k, (n ^ 2) ^ i

lemma G_mul (n k : ℕ) (hn : 2 ≤ n) : (n ^ 2 - 1) * G n k + 1 = n ^ (2 * k) := by
  have h1 : 1 ≤ n ^ 2 := Nat.one_le_pow _ _ (by omega)
  have h := Commute.geom_sum₂_mul (Commute.all ((n : ℤ) ^ 2) 1) k
  simp only [one_pow, mul_one] at h
  have h2 : (((n ^ 2 - 1) * G n k + 1 : ℕ) : ℤ) = ((n ^ (2 * k) : ℕ) : ℤ) := by
    unfold G
    push_cast [Nat.cast_sub h1]
    rw [pow_mul]
    linarith
  exact_mod_cast h2

lemma G_mul_rat (n k : ℕ) (hn : 2 ≤ n) :
    (n : ℚ) ^ (2 * k) - 1 = ((n : ℚ) ^ 2 - 1) * (G n k : ℚ) := by
  have h1 : 1 ≤ n ^ 2 := Nat.one_le_pow _ _ (by omega)
  have h := congrArg (Nat.cast (R := ℚ)) (G_mul n k hn)
  push_cast [Nat.cast_sub h1] at h
  linarith

/-- If every prime of the von Staudt-Clausen sum divides `D`, then `D * B(2k)` is an integer. -/
lemma int_of_dvd (D k : ℕ)
    (hD : ∀ p : ℕ, p.Prime → (p - 1) ∣ 2 * k → p < 2 * k + 2 → p ∣ D) :
    ∃ z : ℤ, (D : ℚ) * bernoulli (2 * k) = z := by
  obtain ⟨z, hz⟩ := Bernoulli.vonStaudt_clausen k
  set P := (range (2 * k + 2)).filter fun p => p.Prime ∧ (p - 1) ∣ 2 * k with hP
  have hz : (z : ℚ) = bernoulli (2 * k) + ∑ p ∈ P, (1 : ℚ) / p := hz
  refine ⟨D * z - ((∑ p ∈ P, D / p : ℕ) : ℤ), ?_⟩
  have h : (D : ℚ) * ∑ p ∈ P, (1 : ℚ) / p = ∑ p ∈ P, ((D / p : ℕ) : ℚ) := by
    rw [mul_sum]
    refine sum_congr rfl fun p hp => ?_
    obtain ⟨h1, h2, h3⟩ := mem_filter.mp hp
    rw [Nat.cast_div (hD p h2 h3 (mem_range.mp h1)) (by exact_mod_cast h2.ne_zero)]
    ring
  have h' : (((∑ p ∈ P, D / p : ℕ) : ℤ) : ℚ) = (D : ℚ) * ∑ p ∈ P, (1 : ℚ) / p := by
    rw [h, Int.cast_natCast, Nat.cast_sum]
  rw [Int.cast_sub, h', Int.cast_mul, Int.cast_natCast]
  rw [hz]
  ring

/-- Conversely, if `y * B(2k)` is an integer, a prime `p` with `(p-1) ∣ 2k` divides `y`. -/
lemma dvd_of_int (y : ℤ) (k p : ℕ) (hp : p.Prime) (hk : (p - 1) ∣ 2 * k) (hk0 : 1 ≤ k) (z0 : ℤ)
    (h : (y : ℚ) * bernoulli (2 * k) = z0) : (p : ℤ) ∣ y := by
  obtain ⟨z, hz⟩ := Bernoulli.vonStaudt_clausen k
  set P := (range (2 * k + 2)).filter fun p => p.Prime ∧ (p - 1) ∣ 2 * k with hP
  have hz : (z : ℚ) = bernoulli (2 * k) + ∑ p ∈ P, (1 : ℚ) / p := hz
  have hpP : p ∈ P := by
    have h1 : p - 1 ≤ 2 * k := Nat.le_of_dvd (by omega) hk
    have h2 := hp.two_le
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), hp, hk⟩
  set Q : ℕ := ∏ q ∈ P.erase p, q with hQ
  have hQp : ¬ p ∣ Q := by
    intro hd
    obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp hd
    obtain ⟨h1, h2⟩ := mem_erase.mp hq
    exact h1 ((Nat.prime_dvd_prime_iff_eq hp (mem_filter.mp h2).2.1).mp hpq).symm
  have hsum : (Q : ℚ) * ∑ q ∈ P.erase p, (1 : ℚ) / q = ((∑ q ∈ P.erase p, Q / q : ℕ) : ℚ) := by
    push_cast
    rw [mul_sum]
    refine sum_congr rfl fun q hq => ?_
    have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast (mem_filter.mp (mem_erase.mp hq).2).2.1.ne_zero
    rw [Nat.cast_div (dvd_prod_of_mem _ hq) hq0]
    ring
  rw [← add_sum_erase P _ hpP] at hz
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  set T : ℕ := ∑ q ∈ P.erase p, Q / q with hT
  have key : (y : ℚ) * Q = p * (Q * y * z - Q * z0 - y * T) := by
    have h1 : bernoulli (2 * k) = z - (1 / p + ∑ q ∈ P.erase p, (1 : ℚ) / q) := by linarith
    rw [← hsum, ← h, h1]
    field_simp
    ring
  have key' : y * Q = p * (Q * y * z - Q * z0 - y * T) := by exact_mod_cast key
  have h2 : (p : ℤ) ∣ y * Q := ⟨_, key'⟩
  rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd h2 with h3 | h3
  · exact h3
  · exact absurd (by exact_mod_cast h3) hQp

lemma rad_pos (m : ℕ) : 0 < rad m := prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos

lemma dvd_rad {p m : ℕ} (hp : p.Prime) (hm : m ≠ 0) (h : p ∣ m) : p ∣ rad m :=
  dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨hp, h, hm⟩)

lemma rad_dvd (m : ℕ) : rad m ∣ m := Nat.prod_primeFactors_dvd m

/-- An integer divisible by all prime factors of `m` is divisible by `rad m`. -/
lemma rad_dvd_int (m : ℕ) (y : ℤ) (h : ∀ p : ℕ, p.Prime → p ∣ m → (p : ℤ) ∣ y) : (rad m : ℤ) ∣ y := by
  rw [Int.natCast_dvd]
  refine prod_primes_dvd _ (fun p hp => (Nat.prime_of_mem_primeFactors hp).prime) fun p hp => ?_
  rw [← Int.natCast_dvd]
  exact h p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)

variable {n : ℕ}

lemma sq_pos (hn : 2 ≤ n) : 0 < n ^ 2 - 1 := by
  have : 2 ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hn 2
  omega

lemma sq_cast (hn : 2 ≤ n) : ((n ^ 2 - 1 : ℕ) : ℚ) = (n : ℚ) ^ 2 - 1 := by
  rw [Nat.cast_sub (Nat.one_le_pow _ _ (by omega))]
  push_cast
  ring

lemma cop (hn : 2 ≤ n) : Nat.Coprime n (n ^ 2 - 1) := by
  have h : n ^ 2 = (n ^ 2 - 1) + 1 := by have := sq_pos hn; omega
  refine Nat.Coprime.symm (Nat.Coprime.coprime_dvd_right (dvd_pow_self n two_ne_zero) ?_)
  rw [h]
  simp

lemma cop_rad (hn : 2 ≤ n) : Nat.Coprime (rad n) (n ^ 2 - 1) :=
  Nat.Coprime.coprime_dvd_left (rad_dvd n) (cop hn)

/-- The product of the primes dividing n (n^2-1). -/
def D (n : ℕ) : ℕ := rad n * rad (n ^ 2 - 1)

lemma A_eq (n : ℕ) : A n * ((n : ℚ) ^ 2 - 1) = D n ∨ (n : ℚ) ^ 2 - 1 = 0 := by
  by_cases h : (n : ℚ) ^ 2 - 1 = 0
  · exact Or.inr h
  · left
    unfold A D
    push_cast
    field_simp

lemma sq_ne (hn : 2 ≤ n) : (n : ℚ) ^ 2 - 1 ≠ 0 := by
  rw [← sq_cast hn]
  exact_mod_cast (sq_pos hn).ne'

lemma A_mul (hn : 2 ≤ n) : A n * ((n : ℚ) ^ 2 - 1) = D n := (A_eq n).resolve_right (sq_ne hn)

lemma D_pos (n : ℕ) : 0 < D n := Nat.mul_pos (rad_pos _) (rad_pos _)

lemma A_pos (hn : 2 ≤ n) : 0 < A n := by
  have h1 : (0 : ℚ) < (n : ℚ) ^ 2 - 1 := by rw [← sq_cast hn]; exact_mod_cast sq_pos hn
  have h2 : (0 : ℚ) < D n := by exact_mod_cast D_pos n
  rw [← A_mul hn] at h2
  exact pos_of_mul_pos_left h2 h1.le

/-- Every prime with `(p-1) ∣ 2k` divides `n`, `n^2-1` or the quotient. -/
lemma prime_cases (hn : 2 ≤ n) (k p : ℕ) (hp : p.Prime) (hk : (p - 1) ∣ 2 * k) :
    p ∣ D n ∨ p ∣ G n k := by
  by_cases h : p ∣ n
  · exact Or.inl ((dvd_rad hp (by omega) h).mul_right _)
  · have hc : Nat.Coprime n p := ((Nat.Prime.coprime_iff_not_dvd hp).mpr h).symm
    obtain ⟨m, hm⟩ := hk
    have h1 : n ^ (2 * k) ≡ 1 [MOD p] := by
      have := (Nat.ModEq.pow_totient hc).pow m
      rwa [Nat.totient_prime hp, ← pow_mul, ← hm, one_pow] at this
    have h2 : p ∣ (n ^ 2 - 1) * G n k := by
      have h3 := (Nat.modEq_iff_dvd' (Nat.one_le_pow (2 * k) n (by omega))).mp h1.symm
      have h4 := G_mul n k hn
      rwa [← h4, Nat.add_sub_cancel] at h3
    rcases (Nat.Prime.dvd_mul hp).mp h2 with h3 | h3
    · exact Or.inl ((dvd_rad hp (sq_pos hn).ne' h3).mul_left _)
    · exact Or.inr h3

lemma term_eq (hn : 2 ≤ n) (k : ℕ) (r : ℚ) :
    r * ((n : ℚ) ^ (2 * k) - 1) * bernoulli (2 * k) =
      (r * ((n : ℚ) ^ 2 - 1)) * (G n k) * bernoulli (2 * k) := by
  rw [G_mul_rat n k hn]
  ring

/-- `A n` works for every `k`. -/
lemma A_works (hn : 2 ≤ n) (k : ℕ) : isIntTerm n k (A n) := by
  obtain ⟨z, hz⟩ := int_of_dvd (D n * G n k) k fun _ hp hk _ => by
    rcases prime_cases hn k _ hp hk with h | h
    · exact h.mul_right _
    · exact h.mul_left _
  refine ⟨z, ?_⟩
  rw [term_eq hn, A_mul hn, ← hz]
  push_cast
  ring

lemma mul_works {k : ℕ} {r : ℚ} (h : isIntTerm n k r) (z : ℤ) : isIntTerm n k (z * r) := by
  obtain ⟨w, hw⟩ := h
  refine ⟨z * w, ?_⟩
  push_cast
  rw [← hw]
  ring

/-- The quotient is prime to `p` for `k = (p-1)/2` if `p` divides `n (n^2-1)`. -/
lemma G_not_dvd (hn : 2 ≤ n) (p k : ℕ) (hp : p.Prime) (hk : 2 * k = p - 1) (hk0 : 1 ≤ k)
    (h : p ∣ n * (n ^ 2 - 1)) : ¬ p ∣ G n k := by
  intro hd
  have : Fact p.Prime := ⟨hp⟩
  have h1 : (G n k : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  unfold G at h1
  push_cast at h1
  rcases (Nat.Prime.dvd_mul hp).mp h with h2 | h2
  · have h3 : (n : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr h2
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [sum_range_succ'] at h1
    simp [h3] at h1
  · have h3 : ((n ^ 2 - 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr h2
    rw [Nat.cast_sub (Nat.one_le_pow _ _ (by omega))] at h3
    push_cast at h3
    have h4 : (n : ZMod p) ^ 2 = 1 := sub_eq_zero.mp h3
    simp only [h4, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one] at h1
    have h5 := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff _ _).mp h1)
    have := hp.two_le
    omega

/-- What works for the exponents that belong to the primes dividing `n (n^2-1)`, and for `k = 1`,
is a multiple of `A n`. -/
lemma multiple (hn : 2 ≤ n) (r : ℚ) (h1 : isIntTerm n 1 r)
    (h : ∀ p k : ℕ, p.Prime → 5 ≤ p → p ∣ n * (n ^ 2 - 1) → 2 * k = p - 1 → isIntTerm n k r) :
    ∃ z : ℤ, r = z * A n := by
  obtain ⟨w, hw⟩ := h1
  have hB : bernoulli (2 * 1) = 1 / 6 := by
    rw [show 2 * 1 = 2 from rfl]
    rw [bernoulli_two, one_div]
  rw [term_eq hn, hB] at hw
  have hG1 : G n 1 = 1 := by simp [G]
  rw [hG1] at hw
  have hy : r * ((n : ℚ) ^ 2 - 1) = ((6 * w : ℤ) : ℚ) := by
    push_cast at hw ⊢
    linarith
  set y : ℤ := 6 * w with hyd
  have hdiv : ∀ p : ℕ, p.Prime → p ∣ n * (n ^ 2 - 1) → (p : ℤ) ∣ y := by
    intro p hp hpn
    by_cases h5 : 5 ≤ p
    · obtain ⟨k, hk⟩ : ∃ k, p - 1 = 2 * k := by
        rcases hp.eq_two_or_odd with h2 | h2
        · omega
        · exact ⟨(p - 1) / 2, by omega⟩
      obtain ⟨z0, hz0⟩ := h p k hp h5 hpn hk.symm
      rw [term_eq hn, hy] at hz0
      have h2 := dvd_of_int (y * G n k) k p hp ⟨1, by omega⟩ (by omega) z0 (by push_cast; exact hz0)
      rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd h2 with h3 | h3
      · exact h3
      · exact absurd (by exact_mod_cast h3) (G_not_dvd hn p k hp hk.symm (by omega) hpn)
    · have h23 : p = 2 ∨ p = 3 := by
        have := hp.two_le
        have h4 : p ≠ 4 := by rintro rfl; exact absurd hp (by norm_num)
        omega
      rcases h23 with rfl | rfl
      · exact ⟨3 * w, by rw [hyd]; push_cast; ring⟩
      · exact ⟨2 * w, by rw [hyd]; push_cast; ring⟩
  have hD : (D n : ℤ) ∣ y := by
    unfold D
    push_cast
    refine IsCoprime.mul_dvd ?_ ?_ ?_
    · rw [Nat.isCoprime_iff_coprime]
      exact (cop_rad hn).coprime_dvd_right (rad_dvd _)
    · exact rad_dvd_int _ _ fun p hp hd => hdiv p hp (hd.mul_right _)
    · exact rad_dvd_int _ _ fun p hp hd => hdiv p hp (hd.mul_left _)
  obtain ⟨z, hz⟩ := hD
  refine ⟨z, mul_right_cancel₀ (sq_ne hn) ?_⟩
  rw [mul_assoc, A_mul hn, hy, hz]
  push_cast
  ring

lemma iff_multiple (hn : 2 ≤ n) (r : ℚ) :
    (∀ k : ℕ, 1 ≤ k → isIntTerm n k r) ↔ ∃ z : ℤ, r = z * A n := by
  constructor
  · intro h
    refine multiple hn r (h 1 le_rfl) fun _ k _ h5 _ hk => h k (by omega)
  · rintro ⟨z, rfl⟩ k _
    exact mul_works (A_works hn k) z

lemma num_den (hn : 2 ≤ n) :
    (A n).num = rad n ∧ (A n).den = (n ^ 2 - 1) / rad (n ^ 2 - 1) := by
  set m := (n ^ 2 - 1) / rad (n ^ 2 - 1) with hm
  have h1 : m * rad (n ^ 2 - 1) = n ^ 2 - 1 := Nat.div_mul_cancel (rad_dvd _)
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h => by
    rw [h, zero_mul] at h1
    exact (sq_pos hn).ne h1
  have hA : A n = ((rad n : ℤ) : ℚ) / ((m : ℤ) : ℚ) := by
    unfold A
    rw [← sq_cast hn, ← h1]
    have h2 : (rad (n ^ 2 - 1) : ℚ) ≠ 0 := by exact_mod_cast (rad_pos _).ne'
    have h3 : (m : ℚ) ≠ 0 := by exact_mod_cast hm0.ne'
    push_cast
    rw [h1]
    field_simp
  have hc : Nat.Coprime (rad n : ℤ).natAbs (m : ℤ).natAbs := by
    simp only [Int.natAbs_natCast]
    exact (cop_rad hn).coprime_dvd_right ⟨_, h1.symm⟩
  constructor
  · rw [hA, Rat.num_div_eq_of_coprime (by exact_mod_cast hm0) hc]
  · have := Rat.den_div_eq_of_coprime (a := (rad n : ℤ)) (b := (m : ℤ)) (by exact_mod_cast hm0) hc
    rw [← hA] at this
    exact_mod_cast this

/-- For `k ≤ 200` a prime above 401 can be dropped from the multiplier. -/
lemma smaller (hn : 2 ≤ n) (p : ℕ) (hp : p.Prime) (hpn : p ∣ n * (n ^ 2 - 1)) (h401 : 401 < p)
    (k : ℕ) (hk0 : 1 ≤ k) (hk : k ≤ 200) : isIntTerm n k (A n / p) := by
  have hpD : p ∣ D n := by
    rcases (Nat.Prime.dvd_mul hp).mp hpn with h | h
    · exact (dvd_rad hp (by omega) h).mul_right _
    · exact (dvd_rad hp (sq_pos hn).ne' h).mul_left _
  obtain ⟨E, hE⟩ := hpD
  obtain ⟨z, hz⟩ := int_of_dvd (E * G n k) k fun q hq hqk hlt => by
    rcases prime_cases hn k q hq hqk with h | h
    · rw [hE] at h
      rcases (Nat.Prime.dvd_mul hq).mp h with h2 | h2
      · have := (Nat.prime_dvd_prime_iff_eq hq hp).mp h2
        omega
      · exact h2.mul_right _
    · exact h.mul_left _
  refine ⟨z, ?_⟩
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have h1 : A n / p * ((n : ℚ) ^ 2 - 1) = E := by
    have h2 := A_mul hn
    rw [hE] at h2
    push_cast at h2
    rw [div_mul_eq_mul_div, h2]
    field_simp
  rw [term_eq hn, h1, ← hz]
  push_cast
  ring

/-- The multipliers that work for `k ≤ 200` have a least positive member. -/
lemma least_exists (hn : 2 ≤ n) :
    ∃ q : ℚ, IsLeast {r : ℚ | 0 < r ∧ ∀ k ∈ Finset.Icc 1 200, isIntTerm n k r} q := by
  have hs : (0 : ℚ) < (n : ℚ) ^ 2 - 1 := by rw [← sq_cast hn]; exact_mod_cast sq_pos hn
  have hc : (0 : ℚ) < 6 / ((n : ℚ) ^ 2 - 1) := by positivity
  -- by `k = 1` every multiplier is a multiple of `6 / (n^2 - 1)`
  have hform : ∀ r : ℚ, (0 < r ∧ ∀ k ∈ Finset.Icc 1 200, isIntTerm n k r) →
      ∃ w : ℕ, r = w * (6 / ((n : ℚ) ^ 2 - 1)) := by
    rintro r ⟨h0, h⟩
    obtain ⟨w, hw⟩ := h 1 (by simp)
    have hB : bernoulli (2 * 1) = 1 / 6 := by
      rw [show 2 * 1 = 2 from rfl]
      rw [bernoulli_two, one_div]
    rw [hB, show 2 * 1 = 2 from rfl] at hw
    have hw0 : (0 : ℚ) < w := by rw [← hw]; positivity
    have hw1 : 0 ≤ w := by exact_mod_cast hw0.le
    lift w to ℕ using hw1
    refine ⟨w, ?_⟩
    have h2 : r * ((n : ℚ) ^ 2 - 1) = 6 * w := by
      push_cast at hw
      linarith
    rw [mul_div_assoc', eq_div_iff hs.ne', h2]
    ring
  classical
  have hex : ∃ w : ℕ, 0 < (w : ℚ) * (6 / ((n : ℚ) ^ 2 - 1)) ∧
      ∀ k ∈ Finset.Icc 1 200, isIntTerm n k ((w : ℚ) * (6 / ((n : ℚ) ^ 2 - 1))) := by
    have hA : 0 < A n ∧ ∀ k ∈ Finset.Icc 1 200, isIntTerm n k (A n) :=
      ⟨A_pos hn, fun k _ => A_works hn k⟩
    obtain ⟨w, hw⟩ := hform _ hA
    rw [hw] at hA
    exact ⟨w, hA⟩
  refine ⟨_, Nat.find_spec hex, fun r hr => ?_⟩
  obtain ⟨w, rfl⟩ := hform r hr
  have := Nat.find_min' hex hr
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast this) hc.le

end OMA.P_oeis_a089655_c2

open OMA.S_oeis_a089655_c2 OMA.P_oeis_a089655_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a089655_c2.main := by
  intro n hn
  obtain ⟨q, hq⟩ := least_exists hn
  refine ⟨iff_multiple hn, num_den hn, q, hq, ⟨fun h p hp hpn => ?_, fun h => ?_⟩⟩
  · by_contra hlt
    have hlt : 401 < p := not_le.mp hlt
    have hA := A_pos hn
    have hp1 : (1 : ℚ) < p := by exact_mod_cast hp.one_lt
    have hle : q ≤ A n / p := hq.2 ⟨by positivity, fun k hk =>
      smaller hn p hp hpn hlt k (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2⟩
    obtain ⟨z, hz⟩ := (iff_multiple hn q).mp h
    have hq0 : 0 < q := hq.1.1
    have hz0 : (0 : ℚ) < z := by
      rw [hz] at hq0
      exact pos_of_mul_pos_left hq0 hA.le
    have hz1 : (1 : ℚ) ≤ z := by
      have : (0 : ℤ) < z := by exact_mod_cast hz0
      exact_mod_cast this
    have h1 : A n / p < A n := div_lt_self hA hp1
    nlinarith
  · refine (iff_multiple hn q).mpr (multiple hn q (hq.1.2 1 (by simp)) fun p k hp h5 hpn hk => ?_)
    have := h p hp hpn
    exact hq.1.2 k (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
