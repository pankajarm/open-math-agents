import OMAStatements.S_oeis_a378258_c2
import Mathlib

/-!
Proof of the completing edition of OEIS A378258.

Part (i): the proof on upstream main (proofs/oeis-a378258.lean), the shorter proof of
@matteson (PR #128709) of the statement of @Volkopat, copied below with its namespace renamed.
Parts (ii) and (iii) by @pankajarm: a comparison lemma for compositions that agree to order n,
uniqueness of the solution over any ring where 2 is not a zero divisor, existence over the
integers by the coefficient recursion (evenness from the mod 4 splitting of the former proof),
and the symmetry f(x) to -f(-x) of the solution modulo 3.
-/

open PowerSeries

namespace OMAA378258C2

private lemma coeff_pow_zero_of_lt (C : PowerSeries ℤ) (hC0 : constantCoeff C = 0) :
    ∀ k n, n < k → coeff n (C ^ k) = 0 := by
  intro k
  induction k with
  | zero => intro n hn; omega
  | succ k ih =>
    intro n hn
    rw [pow_succ, coeff_mul]
    refine Finset.sum_eq_zero fun ab hab => ?_
    have hsum : ab.1 + ab.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
    by_cases h2 : ab.2 = 0
    · rw [h2, coeff_zero_eq_constantCoeff, hC0, mul_zero]
    · rw [ih ab.1 (by omega), zero_mul]

private lemma coeff_pow_self (C : PowerSeries ℤ) (hC0 : constantCoeff C = 0) :
    ∀ k, coeff k (C ^ k) = (coeff 1 C) ^ k := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ, coeff_mul]
    rw [Finset.sum_eq_single (k, 1)]
    · rw [ih]
    · intro ab hab hne
      have hsum : ab.1 + ab.2 = k + 1 := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
      by_cases h2 : ab.2 = 0
      · rw [h2, coeff_zero_eq_constantCoeff, hC0, mul_zero]
      · have hlt : ab.1 < k := by
          rcases ab with ⟨a, b⟩
          by_contra hge
          apply hne
          ext <;> dsimp <;> omega
        rw [coeff_pow_zero_of_lt C hC0 k ab.1 hlt, zero_mul]
    · intro hnot
      exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (by omega)) hnot

private lemma coeff_pow_even_of_mod2_X (C : PowerSeries ℤ)
    (hC0 : constantCoeff C = 0)
    (n : ℕ) (hC_even : ∀ m, 2 ≤ m → m < n → 2 ∣ coeff m C) :
    ∀ k, 2 ≤ k → k < n → 2 ∣ coeff n (C ^ k) := by
  suffices h : ∀ k, 2 ≤ k → ∀ m, k < m → m ≤ n → 2 ∣ coeff m (C ^ k) by
    intro k hk hkn; exact h k hk n hkn le_rfl
  intro k
  induction k with
  | zero => intro h0; omega
  | succ k ih =>
    intro hk m hkm hmn
    cases k with
    | zero => omega
    | succ k' =>
      rw [pow_succ, coeff_mul]
      refine Finset.dvd_sum fun ab hab => ?_
      have hsum : ab.1 + ab.2 = m := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
      by_cases hb0 : ab.2 = 0
      · rw [hb0, coeff_zero_eq_constantCoeff, hC0, mul_zero]; exact dvd_zero 2
      · by_cases ha_lt : ab.1 < k' + 1
        · rw [coeff_pow_zero_of_lt C hC0 (k' + 1) ab.1 ha_lt, zero_mul]; exact dvd_zero 2
        · by_cases ha_eq : ab.1 = k' + 1
          · have hb2 : 2 ≤ ab.2 := by omega
            have hbn : ab.2 < n := by omega
            exact dvd_mul_of_dvd_right (hC_even ab.2 hb2 hbn) _
          · have h1 : 2 ∣ coeff ab.1 (C ^ (k' + 1)) := by
              cases k' with
              | zero =>
                rw [pow_one]
                exact hC_even ab.1 (by omega) (by omega)
              | succ k'' =>
                exact ih (by omega) ab.1 (by omega) (by omega)
            exact dvd_mul_of_dvd_left h1 _

private lemma coeff_sq_zmod2 (f : PowerSeries (ZMod 2)) (n : ℕ) :
    coeff n (f ^ 2) =
      if Even n then coeff (n / 2) f else 0 := by
  have h : expand 2 (by decide) f = f ^ 2 := by
    simpa only [ZMod.frobenius_zmod, MvPowerSeries.map_id, RingHom.id_apply,
      expand] using
      (MvPowerSeries.map_frobenius_expand (σ := Unit) (R := ZMod 2) 2 (by decide) (f := f))
  rw [← h, coeff_expand]
  simp only [even_iff_two_dvd]

private theorem main_proved :
    ∀ (A B : PowerSeries ℤ),
      constantCoeff A = 0 →
      coeff 1 A = 1 →
      A = B + PowerSeries.C (5 : ℤ) * A ^ 2 →
      subst (A - A ^ 2) B = PowerSeries.X →
      ∀ n : ℕ, 1 ≤ n → (Odd (coeff n A) ↔ ∃ k : ℕ, n = 2 ^ k) := by
  intro A B hA0 hA1 hAB hsubst
  set C : PowerSeries ℤ := A - A ^ 2
  have hBC : B = C - PowerSeries.C (4 : ℤ) * A ^ 2 := by
    have h5 : PowerSeries.C (5 : ℤ) = 1 + PowerSeries.C (4 : ℤ) := by
      rw [← map_one PowerSeries.C, ← map_add]; norm_num
    simp only [C]
    rw [h5] at hAB
    linear_combination -hAB
  have hC0 : constantCoeff C = 0 := by
    simp [C, hA0]
  have hB0 : constantCoeff B = 0 := by
    simp [hBC, hC0, hA0]
  have hA2_1 : coeff 1 (A ^ 2) = 0 := by
    rw [pow_two, coeff_mul]
    refine Finset.sum_eq_zero fun ab hab => ?_
    have hsum : ab.1 + ab.2 = 1 := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
    rcases ab with ⟨a, b⟩
    have : a = 0 ∨ b = 0 := by omega
    rcases this with rfl | rfl
    · rw [coeff_zero_eq_constantCoeff, hA0, zero_mul]
    · rw [coeff_zero_eq_constantCoeff, hA0, mul_zero]
  have hC1 : coeff 1 C = 1 := by
    simp [C, hA1, hA2_1]
  have hB1 : coeff 1 B = 1 := by
    rw [hBC, map_sub, coeff_C_mul, hC1, hA2_1]; ring
  have hC_hs : PowerSeries.HasSubst C := PowerSeries.HasSubst.of_constantCoeff_zero hC0
  -- Prove by strong induction: ∀ n ≥ 2, 2 ∣ coeff n C
  have hC_even : ∀ n, 2 ≤ n → 2 ∣ coeff n C := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      have hsub_n := congr_arg (coeff n) hsubst
      rw [coeff_subst' hC_hs, coeff_X, if_neg (by omega)] at hsub_n
      rw [finsum_eq_sum_of_support_subset _ (s := Finset.range (n + 1))] at hsub_n
      · have hmod4 : (∑ k ∈ Finset.range (n + 1),
            coeff k B * coeff n (C ^ k)) % 4 = 0 := by
          have : ∑ k ∈ Finset.range (n + 1),
              coeff k B * coeff n (C ^ k) = 0 := by
            simpa [smul_eq_mul] using hsub_n
          rw [this]; rfl
        have hsplit : ∑ k ∈ Finset.range (n + 1),
            coeff k B * coeff n (C ^ k) =
            coeff n C + coeff n B +
            ∑ k ∈ (Finset.range n).filter (fun k => 2 ≤ k),
              coeff k B * coeff n (C ^ k) := by
          rw [Finset.sum_range_succ, coeff_pow_self C hC0 n, hC1, one_pow, mul_one]
          have hfilt : ∑ k ∈ Finset.range (n - 2),
              coeff (k + 2) B * coeff n (C ^ (k + 2)) =
              ∑ k ∈ (Finset.range n).filter (fun k => 2 ≤ k),
                coeff k B * coeff n (C ^ k) := by
            refine Finset.sum_bij (fun k _ => k + 2) ?_ ?_ ?_ ?_
            · intro k hk; simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢; omega
            · intro k1 _ k2 _ h; omega
            · intro k hk
              simp only [Finset.mem_filter, Finset.mem_range] at hk
              exact ⟨k - 2, Finset.mem_range.mpr (by omega), by omega⟩
            · intro k _; rfl
          have hhead : ∑ k ∈ Finset.range n,
              coeff k B * coeff n (C ^ k) =
              coeff n C +
              ∑ k ∈ Finset.range (n - 2),
                coeff (k + 2) B * coeff n (C ^ (k + 2)) := by
            have hrange : Finset.range n = Finset.range ((n - 2) + 1 + 1) := by congr 1; omega
            rw [hrange, Finset.sum_range_succ', Finset.sum_range_succ']
            simp only [coeff_zero_eq_constantCoeff, hB0, zero_mul, add_zero,
              hB1, one_mul, pow_one]
            ring
          rw [hhead, hfilt]
          ring
        -- Simpler split without sum_range_succ' index mismatch:
        have h4mid : 4 ∣ ∑ k ∈ (Finset.range n).filter (fun k => 2 ≤ k),
            coeff k B * coeff n (C ^ k) := by
          refine Finset.dvd_sum fun k hk => ?_
          simp only [Finset.mem_filter, Finset.mem_range] at hk
          have h2Ck : 2 ∣ coeff k C := ih k hk.1 hk.2
          have h2Bk : 2 ∣ coeff k B := by
            rw [hBC, map_sub, coeff_C_mul]
            exact dvd_sub h2Ck ⟨2 * coeff k (A ^ 2), by ring⟩
          have h2pow : 2 ∣ coeff n (C ^ k) :=
            coeff_pow_even_of_mod2_X C hC0 n (fun m hm1 hm2 => ih m hm2 hm1) k hk.2 hk.1
          obtain ⟨u, hu⟩ := h2Bk
          obtain ⟨v, hv⟩ := h2pow
          exact ⟨u * v, by rw [hu, hv]; ring⟩
        have hBn : coeff n B =
            coeff n C - 4 * coeff n (A ^ 2) := by
          rw [hBC, map_sub, coeff_C_mul]
        obtain ⟨q, hq⟩ := h4mid
        rw [hsplit, hBn, hq] at hmod4
        have : 2 ∣ coeff n C := by omega
        exact this
      · intro k hk
        simp only [Function.mem_support, ne_eq] at hk
        by_contra hnot
        simp only [Finset.mem_coe, Finset.mem_range, not_lt] at hnot
        exact hk (by rw [coeff_pow_zero_of_lt C hC0 k n (by omega), smul_zero])
  -- Now reduce C = A - A^2 mod 2: Φ2 C = X, so Φ2 A = X + (Φ2 A)^2!
  set φ2 : ℤ →+* ZMod 2 := Int.castRingHom (ZMod 2)
  set Φ2 : PowerSeries ℤ →+* PowerSeries (ZMod 2) := map φ2
  have hC_mod2 : Φ2 C = PowerSeries.X := by
    ext m
    rw [coeff_map, coeff_X]
    match m with
    | 0 => rw [coeff_zero_eq_constantCoeff, hC0]; simp [φ2]
    | 1 => rw [hC1]; simp [φ2]
    | k + 2 =>
      rw [if_neg (by omega)]
      obtain ⟨q, hq⟩ := hC_even (k + 2) (by omega)
      rw [hq]; simp only [φ2, map_mul, map_ofNat]
      have : (2 : ZMod 2) = 0 := by decide
      rw [this, zero_mul]
  have hA_eq_mod2 : Φ2 A = PowerSeries.X + (Φ2 A) ^ 2 := by
    have h1 : Φ2 C = Φ2 A - (Φ2 A) ^ 2 := by
      simp only [C, map_sub, map_pow]
    rw [hC_mod2] at h1
    have hadd : ∀ x y : PowerSeries (ZMod 2), x - y = x + y := by
      intro x y; ext k
      have hneg : ∀ z : ZMod 2, -z = z := by decide
      simp [sub_eq_add_neg, hneg]
    have h2 : Φ2 A = (Φ2 A - (Φ2 A) ^ 2) + (Φ2 A) ^ 2 := by ring
    rw [← h1] at h2
    exact h2
  -- Strong induction on n ≥ 1: coeff n (Φ2 A) = 1 ↔ ∃ k, n = 2^k
  have hmod2 : ∀ n, 1 ≤ n → (coeff n (Φ2 A) = 1 ↔ ∃ k : ℕ, n = 2 ^ k) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      have hc := congr_arg (coeff n) hA_eq_mod2
      rw [map_add, coeff_X, coeff_sq_zmod2] at hc
      rcases Nat.even_or_odd n with ⟨q, hq⟩ | ⟨q, hq⟩
      · have hn1 : n ≠ 1 := by omega
        have hq1 : 1 ≤ q := by omega
        have hdiv : n / 2 = q := by omega
        rw [if_neg hn1, zero_add, if_pos ⟨q, hq⟩, hdiv] at hc
        rw [hc]
        have ihq : coeff q (Φ2 A) = 1 ↔ ∃ k : ℕ, q = 2 ^ k := ih q (by omega) hq1
        refine ihq.trans ?_
        constructor
        · rintro ⟨k, rfl⟩; exact ⟨k + 1, by rw [pow_succ]; omega⟩
        · rintro ⟨k, hk⟩
          cases k with
          | zero => omega
          | succ k' => exact ⟨k', by rw [pow_succ] at hk; omega⟩
      · cases q with
        | zero =>
          have hn1 : n = 1 := by omega
          subst hn1
          have hne : ¬ Even 1 := by decide
          rw [if_pos rfl, if_neg hne, add_zero] at hc
          rw [hc]
          exact ⟨fun _ => ⟨0, rfl⟩, fun _ => rfl⟩
        | succ r =>
          have hn1 : n ≠ 1 := by omega
          have hne : ¬ Even n := by rw [Nat.not_even_iff_odd]; exact ⟨r + 1, hq⟩
          rw [if_neg hn1, if_neg hne, add_zero] at hc
          rw [hc]
          constructor
          · intro h01; exact absurd h01 (by decide)
          · rintro ⟨k, hk⟩
            cases k with
            | zero => omega
            | succ k' =>
              have h2 : 2 ∣ n := ⟨2 ^ k', by rw [hk, pow_succ]; ring⟩
              omega
  intro n hn
  have h1 := hmod2 n hn
  rw [coeff_map] at h1
  have hodd : Odd (coeff n A) ↔ φ2 (coeff n A) = 1 := by
    rw [Int.odd_iff]
    constructor
    · intro h
      have hdiv := Int.emod_add_mul_ediv (coeff n A) 2
      have : coeff n A = 1 + 2 * (coeff n A / 2) := by
        rw [← h]; exact hdiv.symm
      rw [this]; simp only [φ2, map_add, map_one, map_mul, map_ofNat]
      have : (2 : ZMod 2) = 0 := by decide
      rw [this, zero_mul, add_zero]
    · intro h
      have hmod := (ZMod.intCast_eq_intCast_iff (coeff n A) 1 2).mp (by simpa [φ2] using h)
      rw [Int.ModEq] at hmod; norm_num at hmod; exact hmod
  exact hodd.trans h1

section Extra

variable {R : Type*} [CommRing R]

lemma pow_sub_pow_dvd (u v : R⟦X⟧) (hu : X ∣ u) (hv : X ∣ v) (n : ℕ) (h : X ^ n ∣ u - v) :
    ∀ k : ℕ, (X : R⟦X⟧) ^ (n + k) ∣ u ^ (k + 1) - v ^ (k + 1) := by
  intro k
  induction k with
  | zero => simpa using h
  | succ k ih =>
    have e : u ^ (k + 1 + 1) - v ^ (k + 1 + 1) = u * (u ^ (k + 1) - v ^ (k + 1)) + v ^ (k + 1) * (u - v) := by ring
    rw [e]
    apply dvd_add
    · rw [show n + (k + 1) = 1 + (n + k) by ring, pow_add, pow_one]
      exact mul_dvd_mul hu ih
    · rw [show n + (k + 1) = (k + 1) + n by ring, pow_add]
      exact mul_dvd_mul (pow_dvd_pow_of_dvd hv _) h

lemma X_dvd_of_cc {u : R⟦X⟧} (hu : constantCoeff u = 0) : (X : R⟦X⟧) ∣ u := by
  rw [X_dvd_iff]; exact hu

lemma trunc_split (f : R⟦X⟧) (n : ℕ) :
    ∃ h : R⟦X⟧, f = (∑ i ∈ Finset.range (n + 1), C (coeff i f) * X ^ i) + X ^ (n + 1) * h := by
  have : (X : R⟦X⟧) ^ (n + 1) ∣ f - ∑ i ∈ Finset.range (n + 1), C (coeff i f) * X ^ i := by
    rw [X_pow_dvd_iff]
    intro m hm
    rw [map_sub, map_sum]
    simp only [coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single m]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · intro hm'; exact absurd (Finset.mem_range.mpr hm) hm'
  obtain ⟨h, hh⟩ := this
  exact ⟨h, by rw [← hh]; ring⟩

lemma comp_diff (f f' u u' : R⟦X⟧) (n : ℕ) (hu0 : constantCoeff u = 0) (hu'0 : constantCoeff u' = 0)
    (hu1 : coeff 1 u = 1) (hf : X ^ n ∣ f - f') (huu : X ^ n ∣ u - u') :
    (X : R⟦X⟧) ^ (n + 1) ∣ subst u f - subst u' f' -
      C (coeff n (f - f') + coeff 1 f' * coeff n (u - u')) * X ^ n := by
  have hsu : HasSubst u := HasSubst.of_constantCoeff_zero' hu0
  have hsu' : HasSubst u' := HasSubst.of_constantCoeff_zero' hu'0
  -- part 1
  obtain ⟨g, hg⟩ := hf
  obtain ⟨v, hv⟩ := X_dvd_of_cc hu0
  have hv0 : constantCoeff v = 1 := by
    have := hu1; rw [hv, coeff_succ_X_mul, coeff_zero_eq_constantCoeff] at this; exact this
  have p1 : subst u f - subst u f' = X ^ n * (v ^ n * subst u g) := by
    rw [← subst_sub hsu, hg, subst_mul hsu, subst_pow hsu, subst_X hsu, hv]; ring
  have cg : coeff n (f - f') = constantCoeff g := by
    rw [hg, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, coeff_zero_eq_constantCoeff]
  have csg : constantCoeff (v ^ n * subst u g) = constantCoeff g := by
    rw [map_mul, map_pow, hv0, one_pow, one_mul]
    rw [← coeff_zero_eq_constantCoeff, coeff_subst' hsu, finsum_eq_single _ 0]
    · simp
    · intro d hd
      rw [coeff_zero_eq_constantCoeff, map_pow, hu0, zero_pow hd, smul_zero]
  have d1 : (X : R⟦X⟧) ^ (n + 1) ∣ subst u f - subst u f' - C (coeff n (f - f')) * X ^ n := by
    rw [p1, cg, pow_succ, ← csg, show X ^ n * (v ^ n * subst u g) - C (constantCoeff (v ^ n * subst u g)) * X ^ n
      = X ^ n * (v ^ n * subst u g - C (constantCoeff (v ^ n * subst u g))) by ring]
    apply mul_dvd_mul_left
    rw [X_dvd_iff]; simp
  -- part 2
  obtain ⟨h, hh⟩ := trunc_split f' n
  have hX : ∀ w : R⟦X⟧, constantCoeff w = 0 → HasSubst w → subst w f' =
      (∑ i ∈ Finset.range (n + 1), C (coeff i f') * w ^ i) + w ^ (n + 1) * subst w h := by
    intro w _ hw
    conv_lhs => rw [hh]
    rw [← coe_substAlgHom hw]
    simp only [map_add, map_sum, map_mul, map_pow]
    rw [coe_substAlgHom hw, subst_X hw]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    rw [subst_C]; rfl
  have d2 : (X : R⟦X⟧) ^ (n + 1) ∣ subst u f' - subst u' f' - C (coeff 1 f' * coeff n (u - u')) * X ^ n := by
    rw [hX u hu0 hsu, hX u' hu'0 hsu']
    have hu : (X : R⟦X⟧) ∣ u := X_dvd_of_cc hu0
    have hu' : (X : R⟦X⟧) ∣ u' := X_dvd_of_cc hu'0
    have e : (∑ i ∈ Finset.range (n + 1), C (coeff i f') * u ^ i) + u ^ (n + 1) * subst u h -
        ((∑ i ∈ Finset.range (n + 1), C (coeff i f') * u' ^ i) + u' ^ (n + 1) * subst u' h) -
        C (coeff 1 f' * coeff n (u - u')) * X ^ n =
        (∑ i ∈ Finset.range (n + 1), C (coeff i f') * (u ^ i - u' ^ i) -
          C (coeff 1 f' * coeff n (u - u')) * X ^ n) +
        (u ^ (n + 1) * subst u h - u' ^ (n + 1) * subst u' h) := by
      rw [← sub_eq_zero]; simp only [mul_sub, Finset.sum_sub_distrib]; ring
    rw [e]
    apply dvd_add
    · -- the sum
      have hsplit : ∀ i ∈ Finset.range (n + 1), (X : R⟦X⟧) ^ (n + 1) ∣
          C (coeff i f') * (u ^ i - u' ^ i) - if i = 1 then C (coeff 1 f' * coeff n (u - u')) * X ^ n else 0 := by
        intro i _
        rcases Nat.lt_or_ge i 2 with hi | hi
        · interval_cases i
          · simp
          · simp only [pow_one, if_true, map_mul]
            rw [show C (coeff 1 f') * (u - u') - C (coeff 1 f') * C (coeff n (u - u')) * X ^ n =
              C (coeff 1 f') * (u - u' - C (coeff n (u - u')) * X ^ n) by ring]
            apply Dvd.dvd.mul_left
            rw [X_pow_dvd_iff]
            intro m hm
            rw [map_sub, coeff_C_mul_X_pow]
            rcases Nat.lt_or_ge m n with hmn | hmn
            · rw [if_neg (by omega), sub_zero]
              exact (X_pow_dvd_iff.mp huu) m hmn
            · rw [if_pos (by omega)]; subst_vars; have : m = n := by omega
              subst this; simp
        · rw [if_neg (by omega), sub_zero]
          apply Dvd.dvd.mul_left
          obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
          exact (pow_dvd_pow X (by omega)).trans (pow_sub_pow_dvd u u' hu hu' n huu k)
      have := Finset.dvd_sum hsplit
      rw [Finset.sum_sub_distrib, Finset.sum_ite_eq' (Finset.range (n + 1)) 1] at this
      by_cases hn : n = 0
      · subst hn
        -- range 1 = {0}; 1 ∉ range 1
        simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, sub_self, mul_zero,
          Finset.mem_singleton, one_ne_zero, if_false, sub_zero] at this ⊢
        rw [pow_one, X_dvd_iff]; simp [hu0, hu'0]
      · rw [if_pos (Finset.mem_range.mpr (by omega))] at this
        exact this
    · apply dvd_sub
      · exact (pow_dvd_pow_of_dvd hu _).mul_right _
      · exact (pow_dvd_pow_of_dvd hu' _).mul_right _
  have := dvd_add d1 d2
  rw [show subst u f - subst u' f' - C (coeff n (f - f') + coeff 1 f' * coeff n (u - u')) * X ^ n =
    (subst u f - subst u f' - C (coeff n (f - f')) * X ^ n) +
      (subst u f' - subst u' f' - C (coeff 1 f' * coeff n (u - u')) * X ^ n) by rw [map_add]; ring]
  exact this


noncomputable def Phi (c : R) (A : R⟦X⟧) : R⟦X⟧ := subst (A - A ^ 2) (A - C c * A ^ 2)

lemma coeff_one_sq {A : R⟦X⟧} (hA0 : constantCoeff A = 0) : coeff 1 (A ^ 2) = 0 := by
  obtain ⟨v, rfl⟩ := X_dvd_of_cc hA0
  rw [show (X * v) ^ 2 = X ^ 2 * v ^ 2 by ring, coeff_X_pow_mul']; simp

lemma sq_diff {A A' : R⟦X⟧} (hA0 : constantCoeff A = 0) (hA'0 : constantCoeff A' = 0) (n : ℕ)
    (h : X ^ n ∣ A - A') : (X : R⟦X⟧) ^ (n + 1) ∣ A ^ 2 - A' ^ 2 := by
  rw [show A ^ 2 - A' ^ 2 = (A - A') * (A + A') by ring, pow_succ]
  exact mul_dvd_mul h (dvd_add (X_dvd_of_cc hA0) (X_dvd_of_cc hA'0))

lemma coeff_eq_zero_of_dvd {f : R⟦X⟧} {n : ℕ} (h : (X : R⟦X⟧) ^ (n + 1) ∣ f) : coeff n f = 0 :=
  (X_pow_dvd_iff.mp h) n (Nat.lt_succ_self n)

lemma phi_diff (c : R) (A A' : R⟦X⟧) (hA0 : constantCoeff A = 0) (hA'0 : constantCoeff A' = 0)
    (hA1 : coeff 1 A = 1) (hA'1 : coeff 1 A' = 1) (n : ℕ) (h : X ^ n ∣ A - A') :
    (X : R⟦X⟧) ^ (n + 1) ∣ Phi c A - Phi c A' - C (2 * coeff n (A - A')) * X ^ n := by
  have hsq := sq_diff hA0 hA'0 n h
  have hsq' : (X : R⟦X⟧) ^ n ∣ A ^ 2 - A' ^ 2 := (pow_dvd_pow X (Nat.le_succ n)).trans hsq
  have hc := coeff_eq_zero_of_dvd hsq
  have key := comp_diff (A - C c * A ^ 2) (A' - C c * A' ^ 2) (A - A ^ 2) (A' - A' ^ 2) n
    (by simp [hA0]) (by simp [hA'0]) (by rw [map_sub, hA1, coeff_one_sq hA0, sub_zero])
    (by rw [show A - C c * A ^ 2 - (A' - C c * A' ^ 2) = (A - A') - C c * (A ^ 2 - A' ^ 2) by ring]
        exact dvd_sub h (hsq'.mul_left _))
    (by rw [show A - A ^ 2 - (A' - A' ^ 2) = (A - A') - (A ^ 2 - A' ^ 2) by ring]
        exact dvd_sub h hsq')
  have e1 : coeff n (A - C c * A ^ 2 - (A' - C c * A' ^ 2)) = coeff n (A - A') := by
    rw [show A - C c * A ^ 2 - (A' - C c * A' ^ 2) = (A - A') - C c * (A ^ 2 - A' ^ 2) by ring,
      map_sub, coeff_C_mul, hc, mul_zero, sub_zero]
  have e2 : coeff n (A - A ^ 2 - (A' - A' ^ 2)) = coeff n (A - A') := by
    rw [show A - A ^ 2 - (A' - A' ^ 2) = (A - A') - (A ^ 2 - A' ^ 2) by ring, map_sub, hc, sub_zero]
  have e3 : coeff 1 (A' - C c * A' ^ 2) = 1 := by
    rw [map_sub, coeff_C_mul, coeff_one_sq hA'0, hA'1]; ring
  rw [e1, e2, e3, one_mul, ← two_mul] at key
  exact key

/-- Agreement below `n` from a divisibility. -/
lemma dvd_of_succ {f : R⟦X⟧} {n : ℕ} (h : (X : R⟦X⟧) ^ (n + 1) ∣ f) : (X : R⟦X⟧) ^ n ∣ f :=
  (pow_dvd_pow X (Nat.le_succ n)).trans h

lemma phi_unique (c : R) (h2 : ∀ r : R, 2 * r = 0 → r = 0) (A A' : R⟦X⟧)
    (hA0 : constantCoeff A = 0) (hA'0 : constantCoeff A' = 0)
    (hA1 : coeff 1 A = 1) (hA'1 : coeff 1 A' = 1) (h : Phi c A = Phi c A') : A = A' := by
  have H : ∀ n, (X : R⟦X⟧) ^ n ∣ A - A' := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have k := phi_diff c A A' hA0 hA'0 hA1 hA'1 n ih
      rw [h, sub_self, zero_sub] at k
      have k2 := coeff_eq_zero_of_dvd k
      rw [map_neg, coeff_C_mul_X_pow, if_pos rfl, neg_eq_zero] at k2
      have k3 := h2 _ k2
      rw [X_pow_dvd_iff]
      intro m hm
      rcases Nat.lt_or_ge m n with hmn | hmn
      · exact (X_pow_dvd_iff.mp ih) m hmn
      · have : m = n := by omega
        subst this; exact k3
  rw [← sub_eq_zero]
  ext m
  simpa using coeff_eq_zero_of_dvd (H (m + 1))




/-- The parent's mod 4 splitting, for any series `T` (not only a solution). -/
lemma key4 (T : ℤ⟦X⟧) (hT0 : constantCoeff T = 0) (hT1 : coeff 1 T = 1) (n : ℕ) (hn : 2 ≤ n)
    (hD : ∀ m, 2 ≤ m → m < n → 2 ∣ coeff m (T - T ^ 2)) :
    4 ∣ coeff n (Phi 5 T) - 2 * coeff n (T - T ^ 2) := by
  set C' : ℤ⟦X⟧ := T - T ^ 2 with hC'
  set B : ℤ⟦X⟧ := T - PowerSeries.C (5 : ℤ) * T ^ 2 with hB
  have hBC : B = C' - PowerSeries.C (4 : ℤ) * T ^ 2 := by
    have h5 : PowerSeries.C (5 : ℤ) = 1 + PowerSeries.C (4 : ℤ) := by
      rw [← map_one PowerSeries.C, ← map_add]; norm_num
    simp only [hB, hC', h5]; ring
  have hC0 : constantCoeff C' = 0 := by simp [hC', hT0]
  have hB0 : constantCoeff B = 0 := by simp [hBC, hC0, hT0]
  have hA2_1 : coeff 1 (T ^ 2) = 0 := coeff_one_sq hT0
  have hC1 : coeff 1 C' = 1 := by simp [hC', hT1, hA2_1]
  have hB1 : coeff 1 B = 1 := by
    rw [hBC, map_sub, coeff_C_mul, hC1, hA2_1]; ring
  have hC_hs : PowerSeries.HasSubst C' := PowerSeries.HasSubst.of_constantCoeff_zero hC0
  have hPhi : Phi 5 T = subst C' B := rfl
  rw [hPhi, coeff_subst' hC_hs]
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.range (n + 1))]
  · have hsplit : ∑ k ∈ Finset.range (n + 1),
        coeff k B • coeff n (C' ^ k) =
        coeff n C' + coeff n B +
        ∑ k ∈ (Finset.range n).filter (fun k => 2 ≤ k),
          coeff k B * coeff n (C' ^ k) := by
      simp only [smul_eq_mul]
      rw [Finset.sum_range_succ, coeff_pow_self C' hC0 n, hC1, one_pow, mul_one]
      have hfilt : ∑ k ∈ Finset.range (n - 2),
          coeff (k + 2) B * coeff n (C' ^ (k + 2)) =
          ∑ k ∈ (Finset.range n).filter (fun k => 2 ≤ k),
            coeff k B * coeff n (C' ^ k) := by
        refine Finset.sum_bij (fun k _ => k + 2) ?_ ?_ ?_ ?_
        · intro k hk; simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢; omega
        · intro k1 _ k2 _ h; omega
        · intro k hk
          simp only [Finset.mem_filter, Finset.mem_range] at hk
          exact ⟨k - 2, Finset.mem_range.mpr (by omega), by omega⟩
        · intro k _; rfl
      have hhead : ∑ k ∈ Finset.range n,
          coeff k B * coeff n (C' ^ k) =
          coeff n C' +
          ∑ k ∈ Finset.range (n - 2),
            coeff (k + 2) B * coeff n (C' ^ (k + 2)) := by
        have hrange : Finset.range n = Finset.range ((n - 2) + 1 + 1) := by congr 1; omega
        rw [hrange, Finset.sum_range_succ', Finset.sum_range_succ']
        simp only [coeff_zero_eq_constantCoeff, hB0, zero_mul, add_zero,
          hB1, one_mul, pow_one]
        ring
      rw [hhead, hfilt]
      ring
    have h4mid : 4 ∣ ∑ k ∈ (Finset.range n).filter (fun k => 2 ≤ k),
        coeff k B * coeff n (C' ^ k) := by
      refine Finset.dvd_sum fun k hk => ?_
      simp only [Finset.mem_filter, Finset.mem_range] at hk
      have h2Ck : 2 ∣ coeff k C' := hD k hk.2 hk.1
      have h2Bk : 2 ∣ coeff k B := by
        rw [hBC, map_sub, coeff_C_mul]
        exact dvd_sub h2Ck ⟨2 * coeff k (T ^ 2), by ring⟩
      have h2pow : 2 ∣ coeff n (C' ^ k) :=
        coeff_pow_even_of_mod2_X C' hC0 n (fun m hm1 hm2 => hD m hm1 hm2) k hk.2 hk.1
      obtain ⟨u, hu⟩ := h2Bk
      obtain ⟨v, hv⟩ := h2pow
      exact ⟨u * v, by rw [hu, hv]; ring⟩
    have hBn : coeff n B = coeff n C' - 4 * coeff n (T ^ 2) := by
      rw [hBC, map_sub, coeff_C_mul]
    obtain ⟨q, hq⟩ := h4mid
    rw [hsplit, hBn, hq]
    exact ⟨q - coeff n (T ^ 2), by ring⟩
  · intro k hk
    simp only [Function.mem_support, ne_eq] at hk
    by_contra hnot
    simp only [Finset.mem_coe, Finset.mem_range, not_lt] at hnot
    exact hk (by rw [coeff_pow_zero_of_lt C' hC0 k n (by omega), smul_zero])

lemma even_core (T : ℤ⟦X⟧) (hT0 : constantCoeff T = 0) (hT1 : coeff 1 T = 1) (N : ℕ) (hN : 2 ≤ N)
    (hsub : ∀ m, 2 ≤ m → m < N → coeff m (Phi 5 T) = 0) : 2 ∣ coeff N (Phi 5 T) := by
  have hD : ∀ m, 2 ≤ m → m < N → 2 ∣ coeff m (T - T ^ 2) := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro hm hmN
      have k := key4 T hT0 hT1 m hm (fun j hj1 hj2 => ih j hj2 hj1 (by omega))
      rw [hsub m hm hmN, zero_sub] at k
      obtain ⟨q, hq⟩ := k
      exact ⟨-q, by linarith⟩
  obtain ⟨q, hq⟩ := key4 T hT0 hT1 N hN hD
  exact ⟨coeff N (T - T ^ 2) + 2 * q, by linarith⟩


/-- The coefficients of the solution, by the coefficient recursion `a(n) = -c(n)/2`. -/
noncomputable def seq (n : ℕ) : ℤ :=
  if n < 2 then (if n = 1 then 1 else 0) else
    -(coeff n (Phi 5 (mk fun m => if _h : m < n then seq m else 0))) / 2
termination_by n

lemma seq_eq (n : ℕ) (hn : 2 ≤ n) :
    seq n = -(coeff n (Phi 5 (mk fun m => if _h : m < n then seq m else 0))) / 2 := by
  rw [seq, if_neg (by omega)]


lemma phi_cc (c : R) (A : R⟦X⟧) (hA0 : constantCoeff A = 0) : constantCoeff (Phi c A) = 0 := by
  unfold Phi
  exact constantCoeff_subst_eq_zero (by change constantCoeff (A - A ^ 2) = 0; simp [hA0]) _ (by simp [hA0])

lemma phi_X (c : R) : Phi c (X : R⟦X⟧) = (X - X ^ 2) - C c * (X - X ^ 2) ^ 2 := by
  have hs : HasSubst ((X : R⟦X⟧) - X ^ 2) := HasSubst.of_constantCoeff_zero' (by simp)
  unfold Phi
  rw [subst_sub hs, subst_mul hs, subst_pow hs, subst_X hs, subst_C]; rfl

lemma phi_coeff1 (c : R) (A : R⟦X⟧) (hA0 : constantCoeff A = 0) (hA1 : coeff 1 A = 1) :
    coeff 1 (Phi c A) = 1 := by
  have h2 : (X : R⟦X⟧) ^ 1 ∣ A - X := by
    rw [pow_one, X_dvd_iff]; simp [hA0]
  have k := phi_diff c A X hA0 (by simp) hA1 (by simp) 1 h2
  have k1 := coeff_eq_zero_of_dvd k
  rw [map_sub, map_sub, coeff_C_mul_X_pow, if_pos rfl, map_sub, hA1, coeff_X, if_pos rfl, sub_self,
    mul_zero, sub_zero, sub_eq_zero, phi_X] at k1
  rw [k1]
  have e : ((X : R⟦X⟧) - X ^ 2) - C c * (X - X ^ 2) ^ 2 = X - X ^ 2 * (1 + C c * (1 - X) ^ 2) := by ring
  rw [e, map_sub, coeff_X, if_pos rfl, coeff_X_pow_mul']; simp

lemma seq_sol : Phi 5 (mk seq) = X := by
  set A : ℤ⟦X⟧ := mk seq with hAdef
  have hA0 : constantCoeff A = 0 := by
    rw [hAdef, ← coeff_zero_eq_constantCoeff, coeff_mk, seq]; simp
  have hA1 : coeff 1 A = 1 := by
    rw [hAdef, coeff_mk, seq]; simp
  have H : ∀ N, ∀ m < N, coeff m (Phi 5 A) = coeff m X := by
    intro N
    induction N with
    | zero => intro m hm; omega
    | succ N ih =>
      intro m hm
      rcases Nat.lt_or_ge m N with hmN | hmN
      · exact ih m hmN
      have hmN' : m = N := by omega
      subst hmN'
      rcases Nat.lt_or_ge m 2 with hm2 | hm2
      · interval_cases m
        · rw [coeff_zero_eq_constantCoeff, phi_cc _ _ hA0]; simp
        · rw [phi_coeff1 _ _ hA0 hA1]; simp
      set T : ℤ⟦X⟧ := mk fun j => if _h : j < m then seq j else 0 with hT
      have hT0 : constantCoeff T = 0 := by
        rw [hT, ← coeff_zero_eq_constantCoeff, coeff_mk, dif_pos (by omega), seq]; simp
      have hT1 : coeff 1 T = 1 := by
        rw [hT, coeff_mk, dif_pos (by omega), seq]; simp
      have hAT : (X : ℤ⟦X⟧) ^ m ∣ A - T := by
        rw [X_pow_dvd_iff]; intro j hj
        rw [map_sub, hT, hAdef, coeff_mk, coeff_mk, dif_pos hj, sub_self]
      have k := phi_diff 5 A T hA0 hT0 hA1 hT1 m hAT
      have hcAT : coeff m (A - T) = seq m := by
        rw [map_sub, hT, hAdef, coeff_mk, coeff_mk, dif_neg (lt_irrefl m), sub_zero]
      rw [hcAT] at k
      have kdvd : (X : ℤ⟦X⟧) ^ m ∣ Phi 5 A - Phi 5 T := by
        have := dvd_add (dvd_of_succ k) (dvd_mul_left ((X : ℤ⟦X⟧) ^ m) (C (2 * seq m)))
        simpa using this
      have hev := even_core T hT0 hT1 m hm2 (by
        intro j hj1 hj2
        have e1 := (X_pow_dvd_iff.mp kdvd) j hj2
        rw [map_sub, sub_eq_zero] at e1
        rw [← e1, ih j hj2, coeff_X, if_neg (by omega)])
      have k1 := coeff_eq_zero_of_dvd k
      rw [map_sub, map_sub, coeff_C_mul_X_pow, if_pos rfl] at k1
      have hs := seq_eq m hm2
      rw [← hT] at hs
      rw [coeff_X, if_neg (by omega)]
      obtain ⟨q, hq⟩ := hev
      rw [hq] at hs
      have : seq m = -q := by rw [hs]; omega
      rw [this, hq] at k1
      linarith
  ext m
  exact H (m + 1) m (Nat.lt_succ_self m)


lemma inv_two_sided (P f : R⟦X⟧) (hP0 : constantCoeff P = 0) (hP1 : IsUnit (coeff 1 P))
    (h : subst P f = X) : subst f P = X := by
  set Q := substInvOfIsUnit P hP1 with hQdef
  have hQ : HasSubst Q := HasSubst.substInvOfIsUnit P hP1
  have hP : HasSubst P := HasSubst.of_constantCoeff_zero' hP0
  have h1 : subst Q P = X := subst_substInvOfIsUnit_right P hP0 hP1
  have hfQ : f = Q := by
    calc f = subst X f := (X_subst f).symm
      _ = subst (subst Q P) f := by rw [h1]
      _ = subst Q (subst P f) := (subst_comp_subst_apply hP hQ f).symm
      _ = Q := by rw [h, subst_X hQ]
  rw [hfQ]; exact h1

/-- `sig f (x) = -f(-x)`. -/
noncomputable def sig (f : R⟦X⟧) : R⟦X⟧ := -(rescale (-1 : R) f)

lemma coeff_sig (f : R⟦X⟧) (n : ℕ) : coeff n (sig f) = -((-1 : R) ^ n * coeff n f) := by
  simp [sig, coeff_rescale]

lemma sig_eq_subst (f : R⟦X⟧) : sig f = -(subst ((-1 : R) • (X : R⟦X⟧)) f) := by
  rw [sig, rescale_eq_subst]

lemma subst_neg' {a : R⟦X⟧} (ha : HasSubst a) (f : R⟦X⟧) : subst a (-f) = -(subst a f) := by
  rw [← coe_substAlgHom ha, map_neg]

lemma subst_sig (f g : R⟦X⟧) (hg0 : constantCoeff g = 0) :
    subst (sig g) (sig f) = sig (subst g f) := by
  set N : R⟦X⟧ := (-1 : R) • X with hN
  have hNs : HasSubst N := HasSubst.of_constantCoeff_zero' (by simp [hN])
  have hg : HasSubst g := HasSubst.of_constantCoeff_zero' hg0
  have hsg0 : constantCoeff (sig g) = 0 := by
    rw [← coeff_zero_eq_constantCoeff, coeff_sig]; simp [hg0]
  have hsg : HasSubst (sig g) := HasSubst.of_constantCoeff_zero' hsg0
  have e1 : subst (sig g) N = subst N g := by
    rw [hN, subst_smul hsg, subst_X hsg, sig_eq_subst]; simp
  rw [sig_eq_subst f, subst_neg' hsg, subst_comp_subst_apply hNs hsg, e1,
    sig_eq_subst (subst g f), subst_comp_subst_apply hg hNs]

lemma sig_X : sig (X : R⟦X⟧) = X := by
  ext n; rw [coeff_sig, coeff_X]; split_ifs with h <;> simp [h]

/-- Over `ZMod 3`, the solution is odd: `sig A = A`. -/
lemma mod3_odd (A : (ZMod 3)⟦X⟧) (hA0 : constantCoeff A = 0) (hA1 : coeff 1 A = 1)
    (h : Phi 5 A = X) : sig A = A := by
  have h5 : (C (5 : ZMod 3) : (ZMod 3)⟦X⟧) = -1 := by
    rw [show (5 : ZMod 3) = -1 by decide, map_neg, map_one]
  set D := A - A ^ 2 with hD
  set B := A - C (5 : ZMod 3) * A ^ 2 with hB
  have hB' : B = A + A ^ 2 := by rw [hB, h5]; ring
  have hD0 : constantCoeff D = 0 := by simp [hD, hA0]
  have hB0 : constantCoeff B = 0 := by simp [hB', hA0]
  have hD1 : coeff 1 D = 1 := by rw [hD, map_sub, hA1, coeff_one_sq hA0, sub_zero]
  have hBD : subst B D = X := inv_two_sided D B hD0 (by rw [hD1]; exact isUnit_one) h
  have hrs : ∀ f g : (ZMod 3)⟦X⟧, rescale (-1 : ZMod 3) (f * g) = rescale (-1) f * rescale (-1) g :=
    fun f g => map_mul _ f g
  have e1 : sig A - (sig A) ^ 2 = sig B := by
    simp only [sig, hB', map_add, pow_two, hrs]; ring
  have e2 : sig A - C (5 : ZMod 3) * (sig A) ^ 2 = sig D := by
    rw [h5]; simp only [sig, hD, map_sub, pow_two, hrs]; ring
  apply phi_unique (5 : ZMod 3) (by decide) (sig A) A
  · rw [← coeff_zero_eq_constantCoeff, coeff_sig]; simp [hA0]
  · exact hA0
  · rw [coeff_sig, hA1]; simp
  · exact hA1
  · rw [h]; unfold Phi; rw [e1, e2, subst_sig D B hB0, hBD, sig_X]


end Extra

lemma phi_of_hyps (A B : ℤ⟦X⟧) (hAB : A = B + PowerSeries.C (5 : ℤ) * A ^ 2)
    (hs : subst (A - A ^ 2) B = X) : Phi 5 A = X := by
  have hB : B = A - PowerSeries.C (5 : ℤ) * A ^ 2 := eq_sub_of_add_eq hAB.symm
  unfold Phi; rw [← hB]; exact hs

lemma three_dvd_even (A : ℤ⟦X⟧) (hA0 : constantCoeff A = 0) (hA1 : coeff 1 A = 1)
    (h : Phi 5 A = X) (n : ℕ) (hn : Even n) : (3 : ℤ) ∣ coeff n A := by
  set φ : ℤ →+* ZMod 3 := Int.castRingHom (ZMod 3)
  set A3 : (ZMod 3)⟦X⟧ := map φ A with hA3
  have hD : HasSubst (A - A ^ 2) := HasSubst.of_constantCoeff_zero' (by simp [hA0])
  have h3 : Phi 5 A3 = X := by
    have e := congrArg (map φ) h
    unfold Phi at e ⊢
    have hm := map_subst (h := φ) hD (A - PowerSeries.C (5 : ℤ) * A ^ 2)
    have hm' : map φ (subst (A - A ^ 2) (A - PowerSeries.C (5 : ℤ) * A ^ 2)) =
        subst (map φ (A - A ^ 2)) (map φ (A - PowerSeries.C (5 : ℤ) * A ^ 2)) := hm
    have h5 : map φ (PowerSeries.C (5 : ℤ)) = PowerSeries.C (5 : ZMod 3) := by
      rw [map_C]; rfl
    rw [hm', map_X, map_sub, map_sub, map_mul, map_pow, h5] at e
    exact e
  have h30 : constantCoeff A3 = 0 := by
    rw [hA3, ← coeff_zero_eq_constantCoeff, coeff_map, coeff_zero_eq_constantCoeff, hA0, map_zero]
  have h31 : coeff 1 A3 = 1 := by rw [hA3, coeff_map, hA1, map_one]
  have hs := mod3_odd A3 h30 h31 h3
  have hc := congrArg (coeff n) hs
  rw [coeff_sig, hn.neg_one_pow, one_mul] at hc
  have hz : coeff n A3 = 0 := by
    generalize coeff n A3 = r at hc
    revert r; decide
  rw [hA3, coeff_map] at hz
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp hz

lemma seq_cc : constantCoeff (mk seq) = 0 := by
  rw [← coeff_zero_eq_constantCoeff, coeff_mk, seq]; simp

lemma seq_one : coeff 1 (mk seq) = 1 := by
  rw [coeff_mk, seq]; simp

end OMAA378258C2

open OMAA378258C2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a378258_c2.main := by
  refine ⟨main_proved, ?_, ?_⟩
  · intro A B hA0 hA1 hAB hs n hn
    have hPhi := phi_of_hyps A B hAB hs
    rcases Nat.even_or_odd n with he | ho
    · obtain ⟨q, hq⟩ := three_dvd_even A hA0 hA1 hPhi n he
      unfold Int.ModEq; constructor <;> omega
    · have hnot : ¬ ∃ k : ℕ, n = 2 ^ k := by
        rintro ⟨k, hk⟩
        cases k with
        | zero => simp at hk; omega
        | succ k =>
          rw [pow_succ] at hk
          obtain ⟨r, hr⟩ := ho
          omega
      have hev : ¬ Odd (coeff n A) := fun h => hnot ((main_proved A B hA0 hA1 hAB hs n (by omega)).mp h)
      rw [Int.not_odd_iff_even] at hev
      obtain ⟨q, hq⟩ := hev
      unfold Int.ModEq; constructor <;> omega
  · refine ⟨mk seq, ⟨seq_cc, seq_one, mk seq - PowerSeries.C (5 : ℤ) * (mk seq) ^ 2, by ring, seq_sol⟩, ?_⟩
    rintro A' ⟨h0, h1, B', hAB, hs⟩
    have hP := phi_of_hyps A' B' hAB hs
    exact phi_unique 5 (fun r hr => by omega) A' (mk seq) h0 seq_cc h1 seq_one (by rw [hP, seq_sol])
