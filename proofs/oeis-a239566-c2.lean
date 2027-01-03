import OMAStatements.S_oeis_a239566_c2
import Mathlib

/-!
# Proof of `oeis-a239566-c2` (Pisot root bound and Shevelev's congruence `round(c_n^prime(m)) ≡ 1 (mod 2*prime(m))`)

- Part 1 (`root_norm_lt_one`): Word-for-word parent proof of the Pisot root bound `‖z‖ < 1` for
  all roots `z ≠ nbonacci n` of `x^n - ∑_{i < n} x^i = 0`, preserved from `@CydeWeys` (PR 69578,
  current proof on `main`, blob `8c77159d4965`).
- Part 2 (`shevelev_congruence`): Defines the integer Newton power-sum sequence `s n k`
  (`s n 0 = n`, `s n k = 2^k - 1` for `1 ≤ k ≤ n`, `s n (k + n) = ∑_{i < n} s n (k + i)`), proves:
  1. Generating function `(1 - ∑_{j=1}^n Y^j) * (∑ s n (k + 1) Y^k) = ∑_{j=1}^n j * Y^(j - 1)` in `ℤ⟦Y⟧`.
  2. For every prime `p`, `(p : ℤ) ∣ s n p - 1` via the finite geometric sum `(1 - H^p) * G = ∑_{m < p} H' * H^m`
     in `(ZMod p)⟦Y⟧`.
  3. Periodicity modulo 2: `s n (k + n + 1) = 2 * s n (k + n) - s n k`, so `s n k` is odd whenever
     `¬ (n + 1 ∣ k)`, hence `(2 * (p : ℤ)) ∣ s n p - 1` for every prime `p > n + 1`.
  4. Root power-sum identity `(s n k : ℂ) = (P_n.roots.map (· ^ k)).sum` via logarithmic derivative
     of `∏_{r ∈ P_n.roots} (1 - r * Y)` in `ℂ⟦Y⟧`.
  5. Simplicity of `c_n = nbonacci n` (`c_n * P_n'(c_n) = ∑_{i < n} (n - i) * c_n^i > 0`) plus
     Part 1 gives `|(nbonacci n) ^ k - (s n k : ℝ)| → 0`, hence `round ((nbonacci n) ^ p) = s n p`
     for all sufficiently large primes `p`.

Credit: `@pankajarm`; extending `@ishaanko` (PR 61934) and `@CydeWeys` (PR 69578, current proof
on `main`).
-/

namespace A239566C2

open OMA.S_oeis_a239566_c2

private lemma sum_geom_two (n : ℕ) :
    ∑ i ∈ Finset.range n, (2 : ℝ) ^ i = 2 ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

private lemma sum_inv_pow_eq_div {x : ℝ} (hx : x ≠ 0) (n : ℕ) :
    ∑ i ∈ Finset.range n, x ^ i / x ^ n = ∑ i ∈ Finset.range n, (x⁻¹) ^ (i + 1) := by
  rw [← Finset.sum_range_reflect (fun i => x ^ i / x ^ n) n]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hin : i < n := Finset.mem_range.mp hi
  have hsub : n - 1 - i + (i + 1) = n := by omega
  conv_lhs => rhs; rw [← hsub]
  rw [pow_add, div_mul_cancel_left₀ (pow_ne_zero _ hx), inv_pow]

private lemma exists_nbonacci_root {n : ℕ} (hn : 2 ≤ n) :
    ∃ c ∈ Set.Ioo (1 : ℝ) 2, c ^ n = ∑ i ∈ Finset.range n, c ^ i := by
  let g : ℝ → ℝ := fun x => x ^ n - ∑ i ∈ Finset.range n, x ^ i
  have hcont : Continuous g :=
    (continuous_pow n).sub (continuous_finsetSum _ fun i _ => continuous_pow i)
  have hg1 : g 1 < 0 := by
    simp only [g, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hg2 : 0 < g 2 := by
    simp only [g, sum_geom_two]
    norm_num
  have hmem : (0 : ℝ) ∈ Set.Ioo (g 1) (g 2) := ⟨hg1, hg2⟩
  obtain ⟨c, hcIoo, hgc⟩ := intermediate_value_Ioo (by norm_num : (1 : ℝ) ≤ 2) hcont.continuousOn hmem
  exact ⟨c, hcIoo, sub_eq_zero.mp hgc⟩

private lemma sum_inv_pow_strictAnti {n : ℕ} (hn : 1 ≤ n) :
    StrictAntiOn (fun x : ℝ => ∑ i ∈ Finset.range n, (x⁻¹) ^ (i + 1)) (Set.Ioi 0) := by
  intro x hx y hy hxy
  have hx0 : 0 < x := hx
  have hy0 : 0 < y := hy
  have hinv : y⁻¹ < x⁻¹ := inv_lt_inv₀ hy0 hx0 |>.mpr hxy
  refine Finset.sum_lt_sum (fun i _ => ?_) ⟨0, Finset.mem_range.mpr hn, ?_⟩
  · exact pow_le_pow_left₀ (by positivity) (le_of_lt hinv) (i + 1)
  · simpa using hinv

private lemma nbonacci_spec {n : ℕ} (hn : 2 ≤ n) :
    1 < nbonacci n ∧ nbonacci n < 2 ∧
      (nbonacci n) ^ n = ∑ i ∈ Finset.range n, (nbonacci n) ^ i ∧
      ∑ i ∈ Finset.range n, ((nbonacci n)⁻¹) ^ (i + 1) = 1 := by
  obtain ⟨c, hcIoo, hceq⟩ := exists_nbonacci_root hn
  have hc_pos : 0 < c := lt_trans zero_lt_one hcIoo.1
  have hS_eq : {x : ℝ | 0 < x ∧ x ^ n = ∑ i ∈ Finset.range n, x ^ i} = {c} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hx0, hxeq⟩
      have hsum_x : ∑ i ∈ Finset.range n, (x⁻¹) ^ (i + 1) = 1 := by
        rw [← sum_inv_pow_eq_div (ne_of_gt hx0) n, ← Finset.sum_div, ← hxeq,
          div_self (pow_ne_zero _ (ne_of_gt hx0))]
      have hsum_c : ∑ i ∈ Finset.range n, (c⁻¹) ^ (i + 1) = 1 := by
        rw [← sum_inv_pow_eq_div (ne_of_gt hc_pos) n, ← Finset.sum_div, ← hceq,
          div_self (pow_ne_zero _ (ne_of_gt hc_pos))]
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := sum_inv_pow_strictAnti (by omega : 1 ≤ n) hx0 hc_pos hlt
        linarith
      · have := sum_inv_pow_strictAnti (by omega : 1 ≤ n) hc_pos hx0 hgt
        linarith
    · rintro rfl
      exact ⟨hc_pos, hceq⟩
  have hnb : nbonacci n = c := by
    rw [nbonacci, hS_eq, csSup_singleton]
  rw [hnb]
  refine ⟨hcIoo.1, hcIoo.2, hceq, ?_⟩
  rw [← sum_inv_pow_eq_div (ne_of_gt hc_pos) n, ← Finset.sum_div, ← hceq,
    div_self (pow_ne_zero _ (ne_of_gt hc_pos))]

private lemma complex_two_mul_sub_one_sq (w : ℂ) :
    ‖2 * w - 1‖ ^ 2 = 4 * ‖w‖ ^ 2 - 4 * w.re + 1 := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp [Complex.normSq_apply]
  ring

private lemma real_eq_of_norm_two_mul_sub_one {w : ℂ} (h : ‖2 * w - 1‖ = 2 * ‖w‖ - 1) :
    w = (‖w‖ : ℂ) := by
  have hsq : ‖2 * w - 1‖ ^ 2 = (2 * ‖w‖ - 1) ^ 2 := by rw [h]
  rw [complex_two_mul_sub_one_sq] at hsq
  have hre : w.re = ‖w‖ := by linarith
  have hns : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have him : w.im = 0 := by
    have him2 : w.im ^ 2 = 0 := by nlinarith
    exact sq_eq_zero_iff.mp him2
  apply Complex.ext
  · simp [hre]
  · simp [him]

private lemma factor_two_sub_one_sub_pow (t : ℝ) (n : ℕ) :
    2 * t - 1 - t ^ (n + 1) = (1 - t) * (∑ i ∈ Finset.range n, t ^ (i + 1) - 1) := by
  induction n with
  | zero =>
    simp
    ring
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]
    calc
      2 * t - 1 - t ^ (n + 1) * t
          = (2 * t - 1 - t ^ (n + 1)) + (1 - t) * t ^ (n + 1) := by ring
      _ = (1 - t) * (∑ i ∈ Finset.range n, t ^ (i + 1) - 1) + (1 - t) * t ^ (n + 1) := by rw [ih]
      _ = (1 - t) * (∑ i ∈ Finset.range n, t ^ (i + 1) + t ^ (n + 1) - 1) := by ring

private lemma root_norm_lt_one :
    ∀ n : ℕ, 2 ≤ n → ∀ z : ℂ, z ^ n - ∑ i ∈ Finset.range n, z ^ i = 0 →
      z ≠ (nbonacci n : ℂ) → ‖z‖ < 1 := by
  intro n hn z hz hzne
  obtain ⟨hc1, _, hceq, hcsum⟩ := nbonacci_spec hn
  set c := nbonacci n
  have hc_pos : 0 < c := lt_trans zero_lt_one hc1
  by_contra hge
  push Not at hge
  have hz_norm_pos : 0 < ‖z‖ := lt_of_lt_of_le zero_lt_one hge
  have hz0 : z ≠ 0 := norm_pos_iff.mp hz_norm_pos
  have hz_eq : z ^ n = ∑ i ∈ Finset.range n, z ^ i := sub_eq_zero.mp hz
  have hz_le_c : ‖z‖ ≤ c := by
    by_contra hgt
    push Not at hgt
    have htri : ‖z‖ ^ n ≤ ∑ i ∈ Finset.range n, ‖z‖ ^ i := by
      calc
        ‖z‖ ^ n = ‖z ^ n‖ := (norm_pow z n).symm
        _ = ‖∑ i ∈ Finset.range n, z ^ i‖ := by rw [hz_eq]
        _ ≤ ∑ i ∈ Finset.range n, ‖z ^ i‖ := norm_sum_le _ _
        _ = ∑ i ∈ Finset.range n, ‖z‖ ^ i := Finset.sum_congr rfl fun i _ => norm_pow z i
    have hdiv : 1 ≤ ∑ i ∈ Finset.range n, (‖z‖⁻¹) ^ (i + 1) := by
      rw [← sum_inv_pow_eq_div (ne_of_gt hz_norm_pos) n, ← Finset.sum_div,
        one_le_div (pow_pos hz_norm_pos n)]
      exact htri
    have hinv_lt : c < ‖z‖ → ‖z‖⁻¹ < c⁻¹ := fun h => inv_lt_inv₀ hz_norm_pos hc_pos |>.mpr h
    have hlt_sum : ∑ i ∈ Finset.range n, (‖z‖⁻¹) ^ (i + 1) <
        ∑ i ∈ Finset.range n, (c⁻¹) ^ (i + 1) := by
      refine Finset.sum_lt_sum (fun i _ => ?_) ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
      · exact pow_le_pow_left₀ (by positivity) (le_of_lt (hinv_lt hgt)) (i + 1)
      · simpa using hinv_lt hgt
    linarith
  have hz_ne_one : z ≠ 1 := by
    rintro rfl
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hz
    have hcast : ((1 - (n : ℂ)) = 0) := by simpa using hz
    have : (1 : ℂ) = (n : ℂ) := sub_eq_zero.mp hcast
    have : 1 = n := by exact_mod_cast this
    omega
  have hmul : z ^ (n + 1) - 2 * z ^ n + 1 = 0 := by
    have hgeom : (z - 1) * ∑ i ∈ Finset.range n, z ^ i = z ^ n - 1 := by
      rw [mul_comm, geom_sum_mul]
    have h0 : (z - 1) * (z ^ n - ∑ i ∈ Finset.range n, z ^ i) = 0 := by
      rw [hz, mul_zero]
    rw [mul_sub, hgeom] at h0
    linear_combination h0
  set w : ℂ := z⁻¹
  have hw_eq : 2 * w - 1 = w ^ (n + 1) := by
    have hdiv : (z ^ (n + 1) - 2 * z ^ n + 1) * w ^ (n + 1) = 0 := by
      rw [hmul, zero_mul]
    have hzw : z * w = 1 := mul_inv_cancel₀ hz0
    have h1 : z ^ (n + 1) * w ^ (n + 1) = 1 := by
      rw [← mul_pow, hzw, one_pow]
    have h2 : z ^ n * w ^ (n + 1) = w := by
      rw [pow_succ, ← mul_assoc, ← mul_pow, hzw, one_pow, one_mul]
    linear_combination -hdiv + h1 - 2 * h2
  have hnorm_w : ‖2 * w - 1‖ = ‖w‖ ^ (n + 1) := by
    rw [hw_eq, norm_pow]
  have hcw_le : c⁻¹ ≤ ‖w‖ := by
    rw [norm_inv]
    exact inv_anti₀ hz_norm_pos hz_le_c
  have hw_le_one : ‖w‖ ≤ 1 := by
    rw [norm_inv]
    exact inv_le_one_of_one_le₀ hge
  rcases eq_or_lt_of_le hcw_le with heq | hlt
  · have hcc : (c⁻¹) ^ (n + 1) = 2 * c⁻¹ - 1 := by
      have hcmul : c ^ (n + 1) - 2 * c ^ n + 1 = 0 := by
        have hgeom : (c - 1) * ∑ i ∈ Finset.range n, c ^ i = c ^ n - 1 := by
          rw [mul_comm, geom_sum_mul]
        have h0 : (c - 1) * (c ^ n - ∑ i ∈ Finset.range n, c ^ i) = 0 := by
          rw [sub_eq_zero.mpr hceq, mul_zero]
        rw [mul_sub, hgeom] at h0
        rw [pow_succ']
        linarith
      have hc0 : c ≠ 0 := ne_of_gt hc_pos
      have hdiv : (c ^ (n + 1) - 2 * c ^ n + 1) * (c⁻¹) ^ (n + 1) = 0 := by
        rw [hcmul, zero_mul]
      have h1 : c ^ (n + 1) * (c⁻¹) ^ (n + 1) = 1 := by
        rw [← mul_pow, mul_inv_cancel₀ hc0, one_pow]
      have h2 : c ^ n * (c⁻¹) ^ (n + 1) = c⁻¹ := by
        rw [pow_succ, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hc0, one_pow, one_mul]
      linarith
    have hnorm_eq : ‖2 * w - 1‖ = 2 * ‖w‖ - 1 := by
      rw [hnorm_w, ← heq, hcc]
    have hw_real := real_eq_of_norm_two_mul_sub_one hnorm_eq
    have hz_eq_c : z = (c : ℂ) := by
      calc
        z = w⁻¹ := (inv_inv z).symm
        _ = ((‖w‖ : ℂ))⁻¹ := by conv_lhs => rw [hw_real]
        _ = (c : ℂ) := by
          rw [← heq]
          push_cast
          rw [inv_inv]
    exact hzne hz_eq_c
  · rcases eq_or_lt_of_le hw_le_one with hw1 | hw_lt1
    · have hsq : ‖2 * w - 1‖ ^ 2 = 1 := by
        rw [hnorm_w, hw1, one_pow, one_pow]
      rw [complex_two_mul_sub_one_sq, hw1] at hsq
      have hre : w.re = 1 := by linarith
      have him : w.im = 0 := by
        have hns : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
          ring
        rw [hw1, hre] at hns
        have : w.im ^ 2 = 0 := by linarith
        exact sq_eq_zero_iff.mp this
      have hw_one : w = 1 := Complex.ext hre him
      have hz_one : z = 1 := by
        calc
          z = w⁻¹ := (inv_inv z).symm
          _ = 1 := by rw [hw_one, inv_one]
      exact hz_ne_one hz_one
    · have hsum_gt : 1 < ∑ i ∈ Finset.range n, ‖w‖ ^ (i + 1) := by
        rw [← hcsum]
        refine Finset.sum_lt_sum (fun i _ => ?_) ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
        · exact pow_le_pow_left₀ (by positivity) (le_of_lt hlt) (i + 1)
        · simpa using hlt
      have hpos_prod : 0 < 2 * ‖w‖ - 1 - ‖w‖ ^ (n + 1) := by
        rw [factor_two_sub_one_sub_pow]
        exact mul_pos (sub_pos.mpr hw_lt1) (sub_pos.mpr hsum_gt)
      have hrev_tri : 2 * ‖w‖ - 1 ≤ ‖2 * w - 1‖ := by
        have htri := norm_add_le (2 * w - 1) 1
        have h2w : 2 * w - 1 + 1 = 2 * w := by ring
        rw [h2w, norm_mul, Complex.norm_ofNat, norm_one] at htri
        linarith
      linarith

/-- Newton power sums `s n k` of `x^n - x^(n-1) - ... - 1` for `k ≥ 1`, with `s n 0 = n`. -/
private def s (n : ℕ) : ℕ → ℤ
  | k =>
    if k = 0 then (n : ℤ)
    else if k ≤ n then 2 ^ k - 1
    else ∑ i ∈ Finset.range n, s n (k - 1 - i)
termination_by k => k
decreasing_by
  all_goals omega

private lemma s_of_le {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    s n k = 2 ^ k - 1 := by
  rw [s]
  simp [show k ≠ 0 by omega, hkn]

private lemma s_of_gt {n k : ℕ} (hkn : n < k) :
    s n k = ∑ i ∈ Finset.range n, s n (k - 1 - i) := by
  rw [s]
  simp [show k ≠ 0 by omega, show ¬ k ≤ n by omega]

private lemma s_mod_two_step {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) :
    s n (k + n + 1) = 2 * s n (k + n) - s n k := by
  have h1 : s n (k + n + 1) = ∑ i ∈ Finset.range n, s n (k + n - i) :=
    s_of_gt (by omega)
  have h2 : s n (k + n) = ∑ i ∈ Finset.range n, s n (k + n - 1 - i) :=
    s_of_gt (by omega)
  have hn1 : n = (n - 1) + 1 := by omega
  have hrange : Finset.range n = Finset.range ((n - 1) + 1) := congrArg Finset.range hn1
  have hsplit1 : ∑ i ∈ Finset.range n, s n (k + n - i) =
      s n (k + n) + ∑ j ∈ Finset.range (n - 1), s n (k + n - 1 - j) := by
    rw [hrange, Finset.sum_range_succ']
    simp only [Nat.sub_zero]
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    congr 1; omega
  have hsplit2 : ∑ i ∈ Finset.range n, s n (k + n - 1 - i) =
      (∑ j ∈ Finset.range (n - 1), s n (k + n - 1 - j)) + s n k := by
    rw [hrange, Finset.sum_range_succ]
    congr 1
    congr 1; omega
  linarith

private lemma s_odd_of_not_dvd {n : ℕ} (hn : 2 ≤ n) :
    ∀ k : ℕ, 1 ≤ k → ¬ (n + 1 ∣ k) → s n k % 2 = 1 := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk1 hndvd
    by_cases hkn : k ≤ n
    · rw [s_of_le hk1 hkn]
      have h2 : (2 : ℤ) ^ k = 2 * 2 ^ (k - 1) := by
        have : k = (k - 1) + 1 := by omega
        conv_lhs => rw [this, pow_succ']
      omega
    · have hkgt : n + 1 < k := by
        by_contra hle
        have heq : k = n + 1 := by omega
        exact hndvd (heq ▸ dvd_refl _)
      have hprev : k - (n + 1) < k := by omega
      have hprev1 : 1 ≤ k - (n + 1) := by omega
      have hprev_ndvd : ¬ (n + 1 ∣ k - (n + 1)) := by
        intro hd
        have heq : k = (k - (n + 1)) + (n + 1) := by omega
        exact hndvd (heq ▸ dvd_add hd (dvd_refl _))
      have hih := ih (k - (n + 1)) hprev hprev1 hprev_ndvd
      have hstep := s_mod_two_step hn hprev1
      have heq : k - (n + 1) + n + 1 = k := by omega
      rw [heq] at hstep
      omega

private lemma s_gf_Z (n : ℕ) (_hn : 2 ≤ n) :
    (1 - ∑ j ∈ Finset.range n, (PowerSeries.X : PowerSeries ℤ) ^ (j + 1)) *
      PowerSeries.mk (fun k => s n (k + 1)) =
      ∑ j ∈ Finset.range n, PowerSeries.C ((j + 1 : ℕ) : ℤ) * (PowerSeries.X : PowerSeries ℤ) ^ j := by
  open PowerSeries in
  let G : PowerSeries ℤ := PowerSeries.mk (fun k => s n (k + 1))
  change (1 - ∑ j ∈ Finset.range n, X ^ (j + 1)) * G =
    ∑ j ∈ Finset.range n, C ((j + 1 : ℕ) : ℤ) * X ^ j
  rw [sub_mul, one_mul, Finset.sum_mul]
  ext k
  rw [map_sub, map_sum, map_sum]
  have hlhs : ∀ j, PowerSeries.coeff k ((X : PowerSeries ℤ) ^ (j + 1) * G) =
      if j + 1 ≤ k then s n (k - (j + 1) + 1) else 0 := by
    intro j
    rw [mul_comm, PowerSeries.coeff_mul_X_pow']
    simp [G]
  have hrhs : ∑ j ∈ Finset.range n,
      PowerSeries.coeff k (C ((j + 1 : ℕ) : ℤ) * (X : PowerSeries ℤ) ^ j) =
      if k < n then ((k + 1 : ℕ) : ℤ) else 0 := by
    simp only [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_range]
  simp only [hlhs, hrhs, G, PowerSeries.coeff_mk]
  by_cases hkn : k < n
  · rw [if_pos hkn, s_of_le (by omega) (by omega)]
    have hsum : ∑ j ∈ Finset.range n, (if j + 1 ≤ k then s n (k - (j + 1) + 1) else 0) =
        ∑ j ∈ Finset.range k, ((2 : ℤ) ^ (k - j) - 1) := by
      have hsub : Finset.range k ⊆ Finset.range n := Finset.range_mono (by omega)
      rw [← Finset.sum_subset hsub]
      · apply Finset.sum_congr rfl
        intro j hj
        rw [Finset.mem_range] at hj
        rw [if_pos (by omega), s_of_le (by omega) (by omega)]
        congr 2; omega
      · intro j hj hjk
        rw [Finset.mem_range] at hj hjk
        rw [if_neg (by omega)]
    rw [hsum]
    have hgeom : ∀ m : ℕ, ∑ j ∈ Finset.range m, ((2 : ℤ) ^ (m - j) - 1) =
        (2 : ℤ) ^ (m + 1) - 2 - (m : ℤ) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ']
        simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub]
        rw [ih, pow_succ]
        push_cast
        ring
    rw [hgeom k]
    push_cast
    ring
  · rw [if_neg hkn, s_of_gt (by omega)]
    have hsum : ∑ j ∈ Finset.range n, (if j + 1 ≤ k then s n (k - (j + 1) + 1) else 0) =
        ∑ i ∈ Finset.range n, s n (k + 1 - 1 - i) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mem_range] at hj
      rw [if_pos (by omega)]
      congr 1; omega
    rw [hsum, sub_self]

private lemma s_prime_dvd {n p : ℕ} (hn : 2 ≤ n) (hp : p.Prime) :
    (p : ℤ) ∣ s n p - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [sub_eq_zero]
  let H : PowerSeries (ZMod p) := ∑ j ∈ Finset.range n, PowerSeries.X ^ (j + 1)
  let G : PowerSeries (ZMod p) := PowerSeries.mk (fun k => (s n (k + 1) : ZMod p))
  have hHG : (1 - H) * G = PowerSeries.derivative (ZMod p) H := by
    have hz := congrArg (PowerSeries.map (Int.castRingHom (ZMod p))) (s_gf_Z n hn)
    have hmapG : PowerSeries.map (Int.castRingHom (ZMod p)) (PowerSeries.mk (fun k => s n (k + 1))) = G := by
      ext k; simp [G]
    have hmapL : PowerSeries.map (Int.castRingHom (ZMod p))
        (1 - ∑ j ∈ Finset.range n, (PowerSeries.X : PowerSeries ℤ) ^ (j + 1)) = 1 - H := by
      simp [H, map_sub, map_sum, map_pow]
    have hmapR : PowerSeries.map (Int.castRingHom (ZMod p))
        (∑ j ∈ Finset.range n, PowerSeries.C ((j + 1 : ℕ) : ℤ) * (PowerSeries.X : PowerSeries ℤ) ^ j) =
        PowerSeries.derivative (ZMod p) H := by
      simp only [H, map_sum, map_mul, map_pow, PowerSeries.map_C, PowerSeries.map_X]
      apply Finset.sum_congr rfl
      intro j _
      rw [PowerSeries.derivative_pow, PowerSeries.derivative_X]
      simp [map_add, map_natCast, map_one]
    rw [map_mul, hmapL, hmapG, hmapR] at hz
    exact hz
  have hgeom : (1 - H ^ p) * G = ∑ m ∈ Finset.range p, PowerSeries.derivative (ZMod p) H * H ^ m := by
    have hf : (1 - H ^ p) = (∑ m ∈ Finset.range p, H ^ m) * (1 - H) := by
      simpa [mul_comm] using (geom_sum_mul_neg H p).symm
    calc (1 - H ^ p) * G = (∑ m ∈ Finset.range p, H ^ m) * ((1 - H) * G) := by
            rw [hf, mul_assoc]
      _ = (∑ m ∈ Finset.range p, H ^ m) * PowerSeries.derivative (ZMod p) H := by rw [hHG]
      _ = ∑ m ∈ Finset.range p, PowerSeries.derivative (ZMod p) H * H ^ m := by
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro m _; ring
  have hU : ∃ U : PowerSeries (ZMod p), H = PowerSeries.X * U ∧ PowerSeries.constantCoeff U = 1 := by
    refine ⟨∑ j ∈ Finset.range n, PowerSeries.X ^ j, ?_, ?_⟩
    · simp only [H, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [pow_succ']
    · rw [map_sum]
      have hn1 : n = (n - 1) + 1 := by omega
      rw [hn1, Finset.sum_range_succ']
      simp [pow_succ]
  obtain ⟨U, hHU, hU0⟩ := hU
  have hcoeff := congrArg (PowerSeries.coeff (p - 1)) hgeom
  have hlhs : PowerSeries.coeff (p - 1) ((1 - H ^ p) * G) = (s n p : ZMod p) := by
    rw [sub_mul, one_mul, map_sub]
    have hHp : H ^ p * G = (U ^ p * G) * PowerSeries.X ^ p := by
      rw [hHU, mul_pow]; ring
    rw [hHp, PowerSeries.coeff_mul_X_pow', if_neg (by have := hp.two_le; omega), sub_zero]
    simp [G, show p - 1 + 1 = p by have := hp.two_le; omega]
  have hrhs : PowerSeries.coeff (p - 1)
      (∑ m ∈ Finset.range p, PowerSeries.derivative (ZMod p) H * H ^ m) = 1 := by
    rw [map_sum]
    have hp1 : p = (p - 1) + 1 := by have := hp.two_le; omega
    have hrange : Finset.range p = Finset.range ((p - 1) + 1) := congrArg Finset.range hp1
    rw [hrange, Finset.sum_range_succ]
    have hzero : ∑ m ∈ Finset.range (p - 1),
        PowerSeries.coeff (p - 1) (PowerSeries.derivative (ZMod p) H * H ^ m) = 0 := by
      apply Finset.sum_eq_zero
      intro m hm
      rw [Finset.mem_range] at hm
      have hd : PowerSeries.derivative (ZMod p) (H ^ (m + 1)) =
          PowerSeries.C ((m + 1 : ℕ) : ZMod p) * (PowerSeries.derivative (ZMod p) H * H ^ m) := by
        rw [PowerSeries.derivative_pow]
        simp [map_add, map_natCast, map_one]
        ring
      have hcd := congrArg (PowerSeries.coeff (p - 1)) hd
      rw [PowerSeries.coeff_derivative, PowerSeries.coeff_C_mul] at hcd
      have hp0 : ((p - 1 : ℕ) : ZMod p) + 1 = 0 := by
        have h1 : (p - 1 : ℕ) + 1 = p := by have := hp.two_le; omega
        have h2 : (((p - 1 : ℕ) + 1 : ℕ) : ZMod p) = (p : ZMod p) := congrArg Nat.cast h1
        simpa [Nat.cast_add, Nat.cast_one, ZMod.natCast_self] using h2
      rw [hp0, mul_zero] at hcd
      have hm_ne : ((m + 1 : ℕ) : ZMod p) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]
        intro hdvd
        have := Nat.le_of_dvd (by omega) hdvd
        omega
      exact (mul_eq_zero.mp hcd.symm).resolve_left hm_ne
    rw [hzero, zero_add]
    have hlast : PowerSeries.derivative (ZMod p) H * H ^ (p - 1) =
        U ^ p * PowerSeries.X ^ (p - 1) +
        (PowerSeries.derivative (ZMod p) U * U ^ (p - 1)) * PowerSeries.X ^ p := by
      have h1 : PowerSeries.derivative (ZMod p) H =
          U + PowerSeries.X * PowerSeries.derivative (ZMod p) U := by
        rw [hHU, Derivation.leibniz, smul_eq_mul, smul_eq_mul, PowerSeries.derivative_X]
        ring
      have h2 : H ^ (p - 1) = PowerSeries.X ^ (p - 1) * U ^ (p - 1) := by
        rw [hHU, mul_pow]
      rw [h1, h2]
      have hxp : PowerSeries.X * PowerSeries.X ^ (p - 1) = (PowerSeries.X : PowerSeries (ZMod p)) ^ p := by
        rw [← pow_succ', show p - 1 + 1 = p by have := hp.two_le; omega]
      have hup : U * U ^ (p - 1) = U ^ p := by
        rw [← pow_succ', show p - 1 + 1 = p by have := hp.two_le; omega]
      calc (U + PowerSeries.X * PowerSeries.derivative (ZMod p) U) * (PowerSeries.X ^ (p - 1) * U ^ (p - 1))
          = (U * U ^ (p - 1)) * PowerSeries.X ^ (p - 1) +
            PowerSeries.derivative (ZMod p) U * U ^ (p - 1) * (PowerSeries.X * PowerSeries.X ^ (p - 1)) := by
            ring
        _ = U ^ p * PowerSeries.X ^ (p - 1) +
            (PowerSeries.derivative (ZMod p) U * U ^ (p - 1)) * PowerSeries.X ^ p := by
            rw [hup, hxp]
    rw [hlast, map_add, PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_mul_X_pow',
      if_pos le_rfl, if_neg (by have := hp.two_le; omega), Nat.sub_self, add_zero,
      PowerSeries.coeff_zero_eq_constantCoeff, map_pow, hU0, one_pow]
  rw [hlhs, hrhs] at hcoeff
  exact hcoeff

private lemma s_two_mul_prime_dvd {n p : ℕ} (hn : 2 ≤ n) (hp : p.Prime) (hpgt : n + 1 < p) :
    (2 * (p : ℤ)) ∣ s n p - 1 := by
  have h2dvd : (2 : ℤ) ∣ s n p - 1 := by
    have hndvd : ¬ (n + 1 ∣ p) := by
      intro hd
      rcases hp.eq_one_or_self_of_dvd (n + 1) hd with h | h <;> omega
    have hodd := s_odd_of_not_dvd hn p hp.pos hndvd
    omega
  have hpdvd : (p : ℤ) ∣ s n p - 1 := s_prime_dvd hn hp
  have hcop : IsCoprime (2 : ℤ) (p : ℤ) := by
    have hnc : Nat.Coprime 2 p := by
      rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
      intro hd
      rcases hp.eq_one_or_self_of_dvd 2 hd with h | h <;> omega
    exact_mod_cast hnc.isCoprime
  exact hcop.mul_dvd h2dvd hpdvd

private lemma prod_X_sub_C_coeff_rev (R : Multiset ℂ) :
    (∀ j ≤ R.card,
      ((R.map (fun r => Polynomial.X - Polynomial.C r)).prod).coeff (R.card - j) =
        ((R.map (fun r => 1 - Polynomial.C r * Polynomial.X)).prod).coeff j) ∧
    (∀ j, R.card < j →
      ((R.map (fun r => 1 - Polynomial.C r * Polynomial.X)).prod).coeff j = 0) := by
  induction R using Multiset.induction_on with
  | empty =>
    refine ⟨fun j hj => ?_, fun j hj => ?_⟩
    · have hj0 : j = 0 := by simpa using hj
      subst hj0; simp
    · simp only [Multiset.card_zero] at hj
      simp [Polynomial.coeff_one, show j ≠ 0 by omega]
  | cons r R ih =>
    set F : Polynomial ℂ := (R.map (fun z => Polynomial.X - Polynomial.C z)).prod
    set G : Polynomial ℂ := (R.map (fun z => 1 - Polynomial.C z * Polynomial.X)).prod
    have hFdeg : ∀ k, R.card < k → F.coeff k = 0 := by
      intro k hk
      apply Polynomial.coeff_eq_zero_of_natDegree_lt
      have hdeg : F.natDegree ≤ R.card := by
        calc F.natDegree ≤ (R.map (fun z => (Polynomial.X - Polynomial.C z).natDegree)).sum := by
              simpa only [Multiset.map_map, Function.comp_def] using
                Polynomial.natDegree_multiset_prod_le (R.map (fun z => Polynomial.X - Polynomial.C z))
          _ ≤ R.card := by
              have hle : R.map (fun z => (Polynomial.X - Polynomial.C z).natDegree) =
                  Multiset.replicate R.card 1 := by
                have : (fun z : ℂ => (Polynomial.X - Polynomial.C z).natDegree) = fun _ => 1 := by
                  ext z; exact Polynomial.natDegree_X_sub_C z
                rw [this, Multiset.map_const']
              rw [hle, Multiset.sum_replicate, smul_eq_mul, mul_one]
      omega
    have hstep1 : ((r ::ₘ R).map (fun z => Polynomial.X - Polynomial.C z)).prod =
        (Polynomial.X - Polynomial.C r) * F := by
      simp [F]
    have hstep2 : ((r ::ₘ R).map (fun z => 1 - Polynomial.C z * Polynomial.X)).prod =
        (1 - Polynomial.C r * Polynomial.X) * G := by
      simp [G]
    rw [hstep1, hstep2, Multiset.card_cons]
    refine ⟨fun j hj => ?_, fun j hj => ?_⟩
    · rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      rw [sub_mul, one_mul, mul_assoc, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      rcases Nat.eq_zero_or_pos j with rfl | hjpos
      · simp only [Nat.sub_zero, Polynomial.coeff_X_mul, Polynomial.coeff_X_mul_zero,
          mul_zero, sub_zero]
        have hgt : R.card < R.card + 1 := by omega
        rw [hFdeg (R.card + 1) hgt, mul_zero, sub_zero]
        simpa using ih.1 0 (Nat.zero_le _)
      · have hj1 : j - 1 ≤ R.card := by omega
        have hsub : R.card + 1 - j = R.card - (j - 1) := by omega
        have hcoeffG : (Polynomial.X * G).coeff j = G.coeff (j - 1) := by
          have hj' : j = (j - 1) + 1 := by omega
          conv_lhs => rw [hj']
          rw [Polynomial.coeff_X_mul]
        rcases eq_or_lt_of_le hj with rfl | hjlt
        · simp only [Nat.sub_self, Polynomial.coeff_X_mul_zero, hcoeffG]
          have h1 : G.coeff (R.card + 1) = 0 := ih.2 (R.card + 1) (by omega)
          have h2 : F.coeff 0 = G.coeff R.card := by
            simpa using ih.1 R.card le_rfl
          have h3 : (R.card + 1 - 1) = R.card := by omega
          rw [h1, h3, h2]
        · have hpos : R.card + 1 - j = (R.card - j) + 1 := by omega
          have hcoeffX : (Polynomial.X * F).coeff (R.card + 1 - j) = F.coeff (R.card - j) := by
            rw [hpos, Polynomial.coeff_X_mul]
          rw [hcoeffX, hcoeffG, hsub, ih.1 j (by omega), ih.1 (j - 1) hj1]
    · rw [sub_mul, one_mul, mul_assoc, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      have hj' : j = (j - 1) + 1 := by omega
      have hcoeffG : (Polynomial.X * G).coeff j = G.coeff (j - 1) := by
        conv_lhs => rw [hj']
        rw [Polynomial.coeff_X_mul]
      rw [hcoeffG, ih.2 j (by omega), ih.2 (j - 1) (by omega), mul_zero, sub_zero]

private lemma multiset_log_deriv (R : Multiset ℂ) :
    (R.map (fun r => (1 - PowerSeries.C r * PowerSeries.X : PowerSeries ℂ))).prod *
      PowerSeries.mk (fun k => (R.map (fun r => r ^ (k + 1))).sum) =
    -(PowerSeries.derivative ℂ
      (R.map (fun r => (1 - PowerSeries.C r * PowerSeries.X : PowerSeries ℂ))).prod) := by
  open PowerSeries in
  induction R using Multiset.induction_on with
  | empty =>
    ext k; simp
  | cons r R ih =>
    set Q : PowerSeries ℂ := (R.map (fun z => (1 - C z * X : PowerSeries ℂ))).prod
    set T : PowerSeries ℂ := PowerSeries.mk (fun k => (R.map (fun z => z ^ (k + 1))).sum)
    set Tr : PowerSeries ℂ := PowerSeries.mk (fun k => r ^ (k + 1))
    have hT : PowerSeries.mk (fun k => ((r ::ₘ R).map (fun z => z ^ (k + 1))).sum) = Tr + T := by
      ext k; simp [Tr, T]
    have hTr : (1 - C r * X) * Tr = C r := by
      ext k
      rw [sub_mul, one_mul, map_sub, show C r * X * Tr = C r * (Tr * X) by ring, coeff_C_mul]
      cases k with
      | zero => simp [Tr]
      | succ k =>
        simp [Tr, pow_succ]
        ring
    have hd1 : PowerSeries.derivative ℂ (1 - C r * X) = -C r := by
      simp [map_sub]
    rw [hT]
    simp only [Multiset.map_cons, Multiset.prod_cons]
    change (1 - C r * X) * Q * (Tr + T) = -(PowerSeries.derivative ℂ ((1 - C r * X) * Q))
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hd1]
    calc (1 - C r * X) * Q * (Tr + T)
        = ((1 - C r * X) * Tr) * Q + (1 - C r * X) * (Q * T) := by ring
      _ = C r * Q + (1 - C r * X) * (-(PowerSeries.derivative ℂ Q)) := by rw [hTr, ih]
      _ = -((1 - C r * X) * PowerSeries.derivative ℂ Q + Q * (-C r)) := by ring

private lemma s_eq_roots_pow_sum {n : ℕ} (hn : 2 ≤ n) :
    let P : Polynomial ℂ := Polynomial.X ^ n - ∑ i ∈ Finset.range n, Polynomial.X ^ i
    ∀ k : ℕ, 1 ≤ k → (s n k : ℂ) = (P.roots.map (fun r => r ^ k)).sum := by
  intro P
  have hPmonic : P.Monic := by
    refine Polynomial.monic_X_pow_sub ?_
    rw [Polynomial.degree_lt_iff_coeff_zero]
    intro m hm
    rw [Polynomial.finsetSum_coeff]
    apply Finset.sum_eq_zero
    intro i hi
    rw [Finset.mem_range] at hi
    rw [Polynomial.coeff_X_pow, if_neg (by omega)]
  have hPdeg : P.natDegree = n := by
    have hlt : (∑ i ∈ Finset.range n, (Polynomial.X : Polynomial ℂ) ^ i).natDegree < n := by
      calc (∑ i ∈ Finset.range n, (Polynomial.X : Polynomial ℂ) ^ i).natDegree
          ≤ (Finset.range n).sup (fun i => ((Polynomial.X : Polynomial ℂ) ^ i).natDegree) :=
            Polynomial.natDegree_sum_le _ _
        _ < n := by
            rw [Finset.sup_lt_iff (by omega : 0 < n)]
            intro i hi
            rw [Finset.mem_range] at hi
            simp [hi]
    have hd : (Polynomial.X ^ n : Polynomial ℂ).natDegree = n := Polynomial.natDegree_X_pow n
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by omega), hd]
  have hPcard : P.roots.card = n :=
    (IsAlgClosed.splits P).natDegree_eq_card_roots.symm.trans hPdeg
  have hPprod : P = (P.roots.map (fun r => Polynomial.X - Polynomial.C r)).prod := by
    have h := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hPmonic
      (by rw [hPcard, hPdeg])
    exact h.symm
  have hQpoly : (P.roots.map (fun r => 1 - Polynomial.C r * Polynomial.X)).prod =
      1 - ∑ j ∈ Finset.range n, (Polynomial.X : Polynomial ℂ) ^ (j + 1) := by
    have hrev := prod_X_sub_C_coeff_rev P.roots
    ext j
    rw [Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_X_pow]
    by_cases hj : j ≤ n
    · have h1 := hrev.1 j (by omega)
      rw [← hPprod, hPcard] at h1
      rw [← h1]
      rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.finsetSum_coeff]
      simp only [Polynomial.coeff_X_pow]
      rcases Nat.eq_zero_or_pos j with rfl | hjpos
      · simp
      · have hne : n - j ≠ n := by omega
        have hmem : n - j ∈ Finset.range n := Finset.mem_range.mpr (by omega)
        have hmem' : j - 1 ∈ Finset.range n := Finset.mem_range.mpr (by omega)
        rw [if_neg hne, if_neg (by omega : j ≠ 0)]
        have hs1 : ∑ x ∈ Finset.range n, (if n - j = x then (1 : ℂ) else 0) = 1 := by
          simp [hmem]
        have hs2 : ∑ x ∈ Finset.range n, (if j = x + 1 then (1 : ℂ) else 0) = 1 := by
          have : ∑ x ∈ Finset.range n, (if j = x + 1 then (1 : ℂ) else 0) =
              ∑ x ∈ Finset.range n, (if j - 1 = x then (1 : ℂ) else 0) := by
            apply Finset.sum_congr rfl
            intro x _
            by_cases hx : j = x + 1 <;> simp [hx, show j - 1 = x ↔ j = x + 1 by omega]
          rw [this]
          simp [hmem']
        rw [hs1, hs2]
    · rw [hrev.2 j (by omega), if_neg (by omega : j ≠ 0)]
      have hs2 : ∑ x ∈ Finset.range n, (if j = x + 1 then (1 : ℂ) else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro x hx
        rw [Finset.mem_range] at hx
        rw [if_neg (by omega)]
      rw [hs2, sub_zero]
  have hQps : (P.roots.map (fun r => (1 - PowerSeries.C r * PowerSeries.X : PowerSeries ℂ))).prod =
      1 - ∑ j ∈ Finset.range n, (PowerSeries.X : PowerSeries ℂ) ^ (j + 1) := by
    have hcoe := congrArg (Polynomial.coeToPowerSeries.ringHom (R := ℂ)) hQpoly
    simpa [Polynomial.coeToPowerSeries.ringHom_apply, map_multiset_prod, Multiset.map_map,
      Function.comp_def, map_sub, map_sum, map_pow, map_mul] using hcoe
  have hG_C : (1 - ∑ j ∈ Finset.range n, (PowerSeries.X : PowerSeries ℂ) ^ (j + 1)) *
      PowerSeries.mk (fun k => (s n (k + 1) : ℂ)) =
      -(PowerSeries.derivative ℂ
        (1 - ∑ j ∈ Finset.range n, (PowerSeries.X : PowerSeries ℂ) ^ (j + 1))) := by
    have hz := congrArg (PowerSeries.map (Int.castRingHom ℂ)) (s_gf_Z n hn)
    have hmapG : PowerSeries.map (Int.castRingHom ℂ) (PowerSeries.mk (fun k => s n (k + 1))) =
        PowerSeries.mk (fun k => (s n (k + 1) : ℂ)) := by
      ext k; simp
    have hmapL : PowerSeries.map (Int.castRingHom ℂ)
        (1 - ∑ j ∈ Finset.range n, (PowerSeries.X : PowerSeries ℤ) ^ (j + 1)) =
        1 - ∑ j ∈ Finset.range n, (PowerSeries.X : PowerSeries ℂ) ^ (j + 1) := by
      simp [map_sub, map_sum, map_pow]
    have hmapR : PowerSeries.map (Int.castRingHom ℂ)
        (∑ j ∈ Finset.range n, PowerSeries.C ((j + 1 : ℕ) : ℤ) * (PowerSeries.X : PowerSeries ℤ) ^ j) =
        -(PowerSeries.derivative ℂ
          (1 - ∑ j ∈ Finset.range n, (PowerSeries.X : PowerSeries ℂ) ^ (j + 1))) := by
      simp only [map_sum, map_mul, map_pow, PowerSeries.map_C, PowerSeries.map_X,
        map_sub, Derivation.map_one_eq_zero, zero_sub, neg_neg]
      apply Finset.sum_congr rfl
      intro j _
      rw [PowerSeries.derivative_pow, PowerSeries.derivative_X]
      simp [map_add, map_natCast, map_one]
    rw [map_mul, hmapL, hmapG, hmapR] at hz
    exact hz
  have hT_C := multiset_log_deriv P.roots
  rw [hQps] at hT_C
  have hQne : (1 - ∑ j ∈ Finset.range n, (PowerSeries.X : PowerSeries ℂ) ^ (j + 1)) ≠ 0 := by
    refine ne_of_apply_ne PowerSeries.constantCoeff ?_
    simp [map_sub, map_sum, pow_succ]
  have heq : PowerSeries.mk (fun k => (s n (k + 1) : ℂ)) =
      PowerSeries.mk (fun k => (P.roots.map (fun r => r ^ (k + 1))).sum) :=
    mul_left_cancel₀ hQne (hG_C.trans hT_C.symm)
  intro k hk
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hc := congrArg (PowerSeries.coeff m) heq
  simpa using hc

private lemma round_eq_of_abs_sub_lt_half {x : ℝ} {m : ℤ} (h : |x - (m : ℝ)| < 1 / 2) :
    round x = m := by
  rw [round_eq]
  rw [Int.floor_eq_iff]
  rw [abs_lt] at h
  constructor <;> linarith

private lemma multiset_norm_sum_le (M : Multiset ℂ) :
    ‖M.sum‖ ≤ (M.map (fun z => ‖z‖)).sum := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons z M ih =>
    simp only [Multiset.sum_cons, Multiset.map_cons]
    exact le_trans (norm_add_le z M.sum) (by linarith)

private lemma shevelev_congruence :
    ∀ n : ℕ, 2 ≤ n →
      (∃ P₀ : ℕ, ∀ p : ℕ, p.Prime → P₀ ≤ p →
        (2 * (p : ℤ)) ∣ (round ((nbonacci n) ^ p) - 1)) ∧
      (∃ k : ℕ, ∀ m : ℕ, k ≤ m →
        (2 * (Nat.nth Nat.Prime (m - 1) : ℤ)) ∣
          (round ((nbonacci n) ^ (Nat.nth Nat.Prime (m - 1))) - 1)) := by
  intro n hn
  obtain ⟨hc1, _, hceq, _⟩ := nbonacci_spec hn
  set c := nbonacci n
  have hc_pos : 0 < c := lt_trans zero_lt_one hc1
  let P : Polynomial ℂ := Polynomial.X ^ n - ∑ i ∈ Finset.range n, Polynomial.X ^ i
  have hPne : P ≠ 0 := by
    intro h0
    have := congrArg (Polynomial.eval (0 : ℂ)) h0
    have h0' : ∑ i ∈ Finset.range n, (0 : ℂ) ^ i = 1 := by
      have hn1 : n = (n - 1) + 1 := by omega
      rw [hn1, Finset.sum_range_succ']
      simp [pow_succ]
    simp [P, zero_pow (by omega : n ≠ 0), h0'] at this
  have hc_root : P.IsRoot (c : ℂ) := by
    simp only [Polynomial.IsRoot, P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_finsetSum]
    have hceqC : (c : ℂ) ^ n = ∑ i ∈ Finset.range n, (c : ℂ) ^ i := by exact_mod_cast hceq
    rw [hceqC, sub_self]
  have hc_mem : (c : ℂ) ∈ P.roots := (Polynomial.mem_roots hPne).mpr hc_root
  have hc_deriv_ne : P.derivative.eval (c : ℂ) ≠ 0 := by
    have hderiv : P.derivative =
        Polynomial.C (n : ℂ) * Polynomial.X ^ (n - 1) -
          ∑ i ∈ Finset.range n, Polynomial.C (i : ℂ) * Polynomial.X ^ (i - 1) := by
      simp [P, Polynomial.derivative_X_pow]
    have hval : (c : ℂ) * P.derivative.eval (c : ℂ) =
        ((∑ i ∈ Finset.range n, ((n - i : ℕ) : ℝ) * c ^ i : ℝ) : ℂ) := by
      rw [hderiv]
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_finsetSum]
      have hmul1 : (c : ℂ) * ((n : ℂ) * (c : ℂ) ^ (n - 1)) = (n : ℂ) * (c : ℂ) ^ n := by
        have : (c : ℂ) * (c : ℂ) ^ (n - 1) = (c : ℂ) ^ n := by
          rw [← pow_succ', show n - 1 + 1 = n by omega]
        linear_combination (n : ℂ) * this
      have hmul2 : (c : ℂ) * ∑ i ∈ Finset.range n, (i : ℂ) * (c : ℂ) ^ (i - 1) =
          ∑ i ∈ Finset.range n, (i : ℂ) * (c : ℂ) ^ i := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        cases i with
        | zero => simp
        | succ i =>
          simp only [Nat.add_sub_cancel]
          rw [pow_succ']
          ring
      rw [mul_sub, hmul1, hmul2]
      have hceqC : (c : ℂ) ^ n = ∑ i ∈ Finset.range n, (c : ℂ) ^ i := by exact_mod_cast hceq
      rw [hceqC, Finset.mul_sum, ← Finset.sum_sub_distrib]
      push_cast
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mem_range] at hi
      have hsub : ((n - i : ℕ) : ℂ) = (n : ℂ) - (i : ℂ) := by
        exact_mod_cast Nat.cast_sub (le_of_lt hi)
      rw [hsub]
      ring
    have hpos : 0 < ∑ i ∈ Finset.range n, ((n - i : ℕ) : ℝ) * c ^ i := by
      refine Finset.sum_pos (fun i hi => ?_) ⟨0, Finset.mem_range.mpr (by omega)⟩
      rw [Finset.mem_range] at hi
      have hni : (0 : ℝ) < ((n - i : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - i by omega)
      exact mul_pos hni (pow_pos hc_pos i)
    intro h0
    rw [h0, mul_zero] at hval
    have h0R : ∑ i ∈ Finset.range n, ((n - i : ℕ) : ℝ) * c ^ i = 0 := by
      exact_mod_cast hval.symm
    linarith
  have hc_count : P.roots.count (c : ℂ) = 1 := by
    have hle : P.roots.count (c : ℂ) ≤ 1 := by
      rw [Polynomial.count_roots]
      by_contra hgt
      push Not at hgt
      have h2 : 2 ≤ P.rootMultiplicity (c : ℂ) := by omega
      have hdvd : (Polynomial.X - Polynomial.C (c : ℂ)) ^ 2 ∣ P :=
        (Polynomial.le_rootMultiplicity_iff hPne).mp h2
      obtain ⟨Q, hQ⟩ := hdvd
      have hd := congrArg (fun f => f.derivative.eval (c : ℂ)) hQ
      simp only [sq, mul_assoc, Polynomial.derivative_mul, Polynomial.derivative_X_sub_C,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C, sub_self, zero_mul, mul_zero, add_zero] at hd
      exact hc_deriv_ne hd
    have hge : 1 ≤ P.roots.count (c : ℂ) := Multiset.count_pos.mpr hc_mem
    omega
  set R_other : Multiset ℂ := P.roots.erase (c : ℂ)
  have hroots_cons : P.roots = (c : ℂ) ::ₘ R_other := (Multiset.cons_erase hc_mem).symm
  have hother_lt : ∀ z ∈ R_other, ‖z‖ < 1 := by
    intro z hz
    have hz_mem : z ∈ P.roots := Multiset.mem_of_mem_erase hz
    have hz_root : z ^ n - ∑ i ∈ Finset.range n, z ^ i = 0 := by
      have h := (Polynomial.mem_roots hPne).mp hz_mem
      simpa [P, Polynomial.IsRoot] using h
    have hz_ne : z ≠ (c : ℂ) := by
      rintro rfl
      have hcnt : R_other.count (c : ℂ) = 0 := by
        rw [Multiset.count_erase_self, hc_count]
      have hpos : 0 < R_other.count (c : ℂ) := Multiset.count_pos.mpr hz
      omega
    exact root_norm_lt_one n hn z hz_root hz_ne
  have hdiff : ∀ k : ℕ, 1 ≤ k →
      |c ^ k - (s n k : ℝ)| ≤ (R_other.map (fun z => ‖z‖ ^ k)).sum := by
    intro k hk
    have hsum := s_eq_roots_pow_sum hn k hk
    rw [hroots_cons, Multiset.map_cons, Multiset.sum_cons] at hsum
    have hsub : (((s n k : ℝ) - c ^ k : ℝ) : ℂ) = (R_other.map (fun z => z ^ k)).sum := by
      push_cast
      rw [hsum]
      ring
    calc |c ^ k - (s n k : ℝ)| = |(s n k : ℝ) - c ^ k| := abs_sub_comm _ _
      _ = ‖(s n k : ℝ) - c ^ k‖ := (Real.norm_eq_abs _).symm
      _ = ‖(((s n k : ℝ) - c ^ k : ℝ) : ℂ)‖ := (Complex.norm_real _).symm
      _ = ‖(R_other.map (fun z => z ^ k)).sum‖ := by rw [hsub]
      _ ≤ ((R_other.map (fun z => z ^ k)).map (fun w => ‖w‖)).sum := multiset_norm_sum_le _
      _ = (R_other.map (fun z => ‖z‖ ^ k)).sum := by
          rw [Multiset.map_map]
          congr 1
          exact Multiset.map_congr rfl fun z _ => norm_pow z k
  have htend : Filter.Tendsto (fun k : ℕ => (R_other.map (fun z => ‖z‖ ^ k)).sum)
      Filter.atTop (nhds 0) := by
    have hlist : ∀ L : List ℂ, (∀ z ∈ L, ‖z‖ < 1) →
        Filter.Tendsto (fun k : ℕ => (L.map (fun z => ‖z‖ ^ k)).sum) Filter.atTop (nhds 0) := by
      intro L hL
      induction L with
      | nil => simp
      | cons z zs ih =>
        simp only [List.map_cons, List.sum_cons]
        have hz0 : Filter.Tendsto (fun k : ℕ => ‖z‖ ^ k) Filter.atTop (nhds 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg z) (hL z (by simp))
        have hzs := ih (fun w hw => hL w (by simp [hw]))
        simpa using hz0.add hzs
    obtain ⟨L, hL⟩ := Quotient.exists_rep R_other
    rw [← hL] at hother_lt ⊢
    exact hlist L (fun z hz => hother_lt z hz)
  have hev : ∀ᶠ k : ℕ in Filter.atTop, (R_other.map (fun z => ‖z‖ ^ k)).sum < 1 / 2 :=
    htend.eventually (gt_mem_nhds (by norm_num))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨K₀, hK₀⟩ := hev
  have hP₀ : ∀ p : ℕ, p.Prime → max K₀ (n + 2) ≤ p →
      (2 * (p : ℤ)) ∣ (round (c ^ p) - 1) := by
    intro p hp hple
    have hround : round (c ^ p) = s n p := by
      refine round_eq_of_abs_sub_lt_half ?_
      exact lt_of_le_of_lt (hdiff p hp.pos) (hK₀ p (le_trans (le_max_left _ _) hple))
    rw [hround]
    exact s_two_mul_prime_dvd hn hp (by omega)
  refine ⟨⟨max K₀ (n + 2), hP₀⟩, ⟨max K₀ (n + 2) + 1, fun m hm => ?_⟩⟩
  have hprime : (Nat.nth Nat.Prime (m - 1)).Prime :=
    Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (m - 1)
  have hge : m - 1 ≤ Nat.nth Nat.Prime (m - 1) :=
    (Nat.nth_strictMono Nat.infinite_setOfPred_prime).id_le (m - 1)
  exact hP₀ _ hprime (by omega)

end A239566C2

theorem OMA.solution : type_of% @OMA.S_oeis_a239566_c2.main :=
  ⟨A239566C2.root_norm_lt_one, A239566C2.shevelev_congruence⟩
