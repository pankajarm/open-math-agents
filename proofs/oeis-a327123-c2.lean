import OMAStatements.S_oeis_a327123_c2

-- Proof of the A327123 edition (oeis-a327123-c2).
-- Part (i): @Salofe's merged proof of oeis-a327123 (PR #17431), in its shortened form now on upstream
-- main, copied with its namespace renamed and its final theorem turned into `parent_main`.
-- Its own header comment follows unchanged:
-- Yanev and Kotesovec's identity. First proof in PR #17431, with a subsequent shortening in site receipt #10990.
-- Part (ii): the g.f. expansion of the name, not taken from the parent proof.

namespace OMA.A327123c2Proof

open Finset Real OMA.S_oeis_a327123_c2

private lemma sine_half_turn (m : ℕ) :
    sin ((m : ℝ) * π / 2) = if m % 2 = 1 then (-1 : ℝ) ^ ((m - 1) / 2) else 0 := by
  rcases Nat.even_or_odd m with ⟨q, rfl⟩ | ⟨q, rfl⟩
  · rw [if_neg (by omega)]
    convert sin_nat_mul_pi q using 2
    push_cast
    ring
  · rw [if_pos (by omega), show (2 * q + 1 - 1) / 2 = q by omega]
    rw [show ((2 * q + 1 : ℕ) : ℝ) * π / 2 = π / 2 + q * π by push_cast; ring,
      sin_add_nat_mul_pi, sin_pi_div_two, mul_one]

theorem parent_main :
    ∀ n : ℕ, 1 ≤ n →
      (a n : ℝ) = ∑ k ∈ Icc 1 n, sin ((Nat.gcd k n : ℝ) * π / 2) := by
  intro n hn
  let f (d : ℕ) := sin ((d : ℝ) * π / 2)
  change (a n : ℝ) = ∑ k ∈ Icc 1 n, f (k.gcd n)
  simp_rw [Nat.gcd_comm _ n]
  -- Exchanging the endpoints preserves the sum because gcd(n,0) = gcd(n,n).
  rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sub _ (by omega), sum_range_succ]
  simp only [sum_range_one, Nat.gcd_zero_right, Nat.gcd_self, add_sub_cancel_right]
  have hm (k : ℕ) (_ : k ∈ range n) : n.gcd k ∈ n.divisors :=
    Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left .., by omega⟩
  rw [← sum_fiberwise_of_maps_to' hm f]
  simp only [sum_const, nsmul_eq_mul]
  unfold a
  push_cast
  conv_lhs => rw [← Nat.sum_div_divisors]
  apply sum_congr rfl
  intro d hd
  have h := Nat.dvd_of_mem_divisors hd
  simp only [Nat.div_div_self h (by omega), ← Nat.totient_div_of_dvd h, f, sine_half_turn]
  split_ifs <;> simp [mul_comm]

section GF

open PowerSeries
open scoped PowerSeries.WithPiTopology

private lemma inv_one_add_X_pow {k : ℕ} (hk : 0 < k) :
    ((1 + X ^ (2 * k) : ℚ⟦X⟧))⁻¹ =
      mk fun m => if 2 * k ∣ m then (-1 : ℚ) ^ (m / (2 * k)) else 0 := by
  symm
  rw [PowerSeries.eq_inv_iff_mul_eq_one (by simp [zero_pow (show 2 * k ≠ 0 by omega)])]
  ext m
  rw [mul_add, mul_one, map_add, coeff_mul_X_pow', coeff_one]
  simp only [coeff_mk]
  have h2k : 0 < 2 * k := by omega
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 2 * k ∧ m = 2 * k * q + r :=
    ⟨m / (2 * k), m % (2 * k), Nat.mod_lt _ h2k, (Nat.div_add_mod _ _).symm⟩
  by_cases hr0 : r = 0
  · subst hr0
    simp only [add_zero]
    rcases q with _ | q
    · simp; omega
    · have e : 2 * k * (q + 1) - 2 * k = 2 * k * q := by rw [Nat.mul_succ]; omega
      have hle : 2 * k ≤ 2 * k * (q + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos q)
      have hne : 2 * k * (q + 1) ≠ 0 := by positivity
      rw [if_pos hle, e, if_pos (dvd_mul_right _ _), if_pos (dvd_mul_right _ _), if_neg hne,
        Nat.mul_div_cancel_left _ h2k, Nat.mul_div_cancel_left _ h2k, pow_succ]
      ring
  · have nd : ∀ t, ¬ 2 * k ∣ 2 * k * t + r := fun t => by
      rw [Nat.dvd_add_right (dvd_mul_right _ _)]; exact Nat.not_dvd_of_pos_of_lt (by omega) hr
    have hne : 2 * k * q + r ≠ 0 := by omega
    rw [if_neg (nd q), if_neg hne, zero_add]
    by_cases hle : 2 * k ≤ 2 * k * q + r
    · rw [if_pos hle]
      rcases q with _ | q
      · omega
      · have e : 2 * k * (q + 1) + r - 2 * k = 2 * k * q + r := by rw [Nat.mul_succ]; omega
        rw [e, if_neg (nd q)]
    · rw [if_neg hle]

private lemma coeff_term (n k : ℕ) (hk : 0 < k) :
    coeff n ((Nat.totient k : ℚ⟦X⟧) * X ^ k * (1 + X ^ (2 * k))⁻¹) =
      if k ∣ n ∧ (n / k) % 2 = 1 then (-1 : ℚ) ^ ((n / k - 1) / 2) * (Nat.totient k : ℚ) else 0 := by
  rw [mul_assoc, ← map_natCast (C (R := ℚ)), coeff_C_mul, mul_comm (X ^ k), coeff_mul_X_pow',
    inv_one_add_X_pow hk]
  by_cases hkn : k ∣ n
  · obtain ⟨q, rfl⟩ := hkn
    rw [Nat.mul_div_cancel_left _ hk]
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · simp
    have hle : k ≤ k * q := Nat.le_mul_of_pos_right _ hq
    have e : k * q - k = k * (q - 1) := by rw [Nat.mul_sub, mul_one]
    have hd : 2 * k ∣ k * (q - 1) ↔ q % 2 = 1 := by
      rw [show 2 * k = k * 2 by ring, Nat.mul_dvd_mul_iff_left hk]; omega
    rw [if_pos hle, coeff_mk, e]
    by_cases hqo : q % 2 = 1
    · rw [if_pos (hd.2 hqo), if_pos ⟨dvd_mul_right _ _, hqo⟩, show 2 * k = k * 2 by ring,
        Nat.mul_div_mul_left _ _ hk, mul_comm]
    · rw [if_neg (fun h => hqo (hd.1 h)), if_neg (fun h => hqo h.2), mul_zero]
  · have hR : ¬ (k ∣ n ∧ (n / k) % 2 = 1) := fun h => hkn h.1
    rw [if_neg hR]
    split_ifs with h1
    · rw [coeff_mk, if_neg, mul_zero]
      intro h2
      apply hkn
      have h3 : k ∣ n - k := (Dvd.intro_left 2 rfl).trans h2
      have h4 : k ∣ n - k + k := Nat.dvd_add h3 (dvd_refl k)
      rwa [Nat.sub_add_cancel h1] at h4
    · rw [mul_zero]


private theorem gfHasSum :
    HasSum (fun k : ℕ => (Nat.totient (k + 1) : ℚ⟦X⟧) * X ^ (k + 1) * (1 + X ^ (2 * (k + 1)))⁻¹)
      (mk fun n => (a n : ℚ)) := by
  rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]
  intro n
  simp_rw [coeff_mk, coeff_term n _ (Nat.succ_pos _)]
  have hz : ∀ k ∉ Finset.range n,
      (if (k + 1) ∣ n ∧ (n / (k + 1)) % 2 = 1 then
        (-1 : ℚ) ^ ((n / (k + 1) - 1) / 2) * (Nat.totient (k + 1) : ℚ) else 0) = 0 := by
    intro k hk
    rw [Finset.mem_range, not_lt] at hk
    rw [if_neg]
    rintro ⟨h1, h2⟩
    have : n / (k + 1) = 0 := Nat.div_eq_of_lt (by omega)
    omega
  set g : ℕ → ℚ := fun k => if k ∣ n ∧ (n / k) % 2 = 1 then
        (-1 : ℚ) ^ ((n / k - 1) / 2) * (Nat.totient k : ℚ) else 0 with hg
  have key : (a n : ℚ) = ∑ k ∈ Finset.range n, g (k + 1) := by
    rw [Finset.range_eq_Ico, Finset.sum_Ico_add', zero_add]
    unfold a
    push_cast
    apply Finset.sum_subset_zero_on_sdiff
    · intro k hk
      have := Nat.mem_divisors.mp hk
      rw [Finset.mem_Ico]
      exact ⟨Nat.pos_of_dvd_of_pos this.1 (Nat.pos_of_ne_zero this.2),
        Nat.lt_succ_of_le (Nat.le_of_dvd (Nat.pos_of_ne_zero this.2) this.1)⟩
    · intro k hk
      rw [Finset.mem_sdiff] at hk
      rw [hg]; dsimp only
      rw [if_neg]
      rintro ⟨h1, -⟩
      have := Finset.mem_Ico.mp hk.1
      exact hk.2 (Nat.mem_divisors.mpr ⟨h1, by omega⟩)
    · intro k hk
      rw [hg]; dsimp only
      have hkn := Nat.dvd_of_mem_divisors hk
      by_cases h : n / k % 2 = 1
      · rw [if_pos h, if_pos ⟨hkn, h⟩]
      · rw [if_neg h, if_neg (fun h' => h h'.2)]
  rw [key]
  exact hasSum_sum_of_ne_finset_zero hz

end GF

end OMA.A327123c2Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a327123_c2.main :=
  ⟨OMA.A327123c2Proof.parent_main, OMA.A327123c2Proof.gfHasSum⟩
