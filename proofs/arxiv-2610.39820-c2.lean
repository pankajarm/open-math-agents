import OMAStatements.S_arxiv_2610_39820_c2

/-!
# Proof of `OMA.S_arxiv_2610_39820_c2.main`

Credit: @pankajarm (corrected edition); parent statement `arxiv-2610.39820` (PR #53378) by
@marcusbuffett, first proof (PR #54496) by @ivillar, and shorter proof on upstream main
(PR #88172) by @AmitPinchasi.
-/

open OMA.S_arxiv_2610_39820_c2
open scoped BigOperators

namespace OMA.S_arxiv_2610_39820_c2_Proof

/-!
## Part 1. Parent theorem `arxiv-2610.39820` preserved verbatim
Adapted from `@ivillar` (PR #54496) and `@AmitPinchasi` (PR #88172).
-/

private lemma alg (c x0 : ℚ) (h : Function.minimalPeriod (f c) x0 = 3) :
    let u := x0 + f c x0
    u ≠ 0 ∧ u ≠ -1 ∧ x0 + f c (f c x0) = -1 / (1 + u) ∧ x0 = x0T u ∧ c = cT u := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨hper, hfix⟩ := Function.minimalPeriod_eq_prime_iff.mp h
  let x1 := f c x0; let x2 := f c x1
  have h1 : x1 = x0 ^ 2 + c := rfl
  have h2 : x2 = x1 ^ 2 + c := rfl
  have h3 : x0 = x2 ^ 2 + c := by
    have hp : (f c)^[3] x0 = x0 := hper
    simpa [Function.iterate_succ_apply', x1, x2, f] using hp.symm
  have hd : x0 - x1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hfix)
  let u := x0 + x1; let v := x0 + x2; let w := x1 + x2
  have k1 : 1 + u + u * w = 0 := (mul_eq_zero.mp (by
    dsimp [u, w]
    linear_combination h3 - h2 + (1 + x1 + x2) * (h2 - h1) : (x0 - x1) * _ = 0)).resolve_left hd
  have k2 : u * w * v = 1 := sub_eq_zero.mp <| (mul_eq_zero.mp (by
    dsimp [u, v, w]
    linear_combination h1 - h3 + (x0 + x2) * (h3 - h2 + (x1 + x2) * (h2 - h1)) :
      (x0 - x1) * (_ - 1) = 0)).resolve_left hd
  have hu : u ≠ 0 := fun e => by simp [e] at k2
  have hu1 : 1 + u ≠ 0 := fun e => by
    have : u * w = 0 := by linear_combination k1 - e
    simp [this] at k2
  have hu1' : u + 1 ≠ 0 := by rwa [add_comm]
  have hv : v * (1 + u) = -1 := by linear_combination v * k1 - k2
  have hx0 : x0 = x0T u := by
    unfold x0T
    rw [eq_div_iff (mul_ne_zero (mul_ne_zero two_ne_zero hu) hu1')]
    dsimp [u, v, w] at hv k1 ⊢
    linear_combination u * hv - (1 + u) * k1
  refine ⟨hu, fun e => hu1 (by linarith), (eq_div_iff hu1).mpr hv, hx0, ?_⟩
  have hc : c = u - x0 - x0 ^ 2 := by dsimp [u]; linear_combination -h1
  change c = cT u
  generalize (u : ℚ) = t at hu hu1' hx0 hc ⊢
  rw [hc, hx0]
  unfold x0T cT
  field_simp
  ring

private lemma param (t : ℚ) (h0 : t ≠ 0) (h1 : t ≠ -1) :
    (f (cT t) (x0T t) = x1T t ∧ f (cT t) (x1T t) = x2T t ∧ f (cT t) (x2T t) = x0T t) ∧
    x0T t + x1T t = t ∧ x1T t ≠ x0T t := by
  have h1' : t + 1 ≠ 0 := fun e => h1 (by linarith)
  refine ⟨by unfold f cT x0T x1T x2T; refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring,
    by unfold x0T x1T; field_simp; ring, fun h => ?_⟩
  have e : x0T t - x1T t = (t ^ 2 + t + 1) / (t * (t + 1)) := by unfold x0T x1T; field_simp; ring
  rw [h, sub_self] at e
  rcases div_eq_zero_iff.mp e.symm with h2 | h2
  · nlinarith [sq_nonneg (t + 1 / 2)]
  · exact mul_ne_zero h0 h1' h2

private lemma part1_parent :
    (∀ c x₀ : ℚ, Function.minimalPeriod (f c) x₀ = 3 →
      x₀ + f c x₀ ≠ 0 ∧ x₀ + f c x₀ ≠ -1 ∧
        x₀ + f c (f c x₀) = -1 / (1 + (x₀ + f c x₀))) ∧
    (∀ t : ℚ, t ≠ 0 → t ≠ -1 →
      Function.minimalPeriod (f (cT t)) (x0T t) = 3 ∧ f (cT t) (x0T t) = x1T t ∧
        f (cT t) (x1T t) = x2T t ∧ f (cT t) (x2T t) = x0T t) ∧
    (∀ c x₀ : ℚ, Function.minimalPeriod (f c) x₀ = 3 →
      ∃! t : ℚ, t ≠ 0 ∧ t ≠ -1 ∧ c = cT t ∧ x₀ = x0T t) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  refine ⟨fun c x0 h => by obtain ⟨a1, a2, a3, -, -⟩ := alg c x0 h; exact ⟨a1, a2, a3⟩,
    fun t h0 h1 => ?_, fun c x0 h => ?_⟩
  · obtain ⟨⟨e1, e2, e3⟩, _, hne⟩ := param t h0 h1
    refine ⟨Function.minimalPeriod_eq_prime ?_ (fun hf => hne (e1 ▸ hf)), e1, e2, e3⟩
    show f (cT t) (f (cT t) (f (cT t) (x0T t))) = x0T t
    rw [e1, e2, e3]
  · obtain ⟨a1, a2, -, a4, a5⟩ := alg c x0 h
    refine ⟨x0 + f c x0, ⟨a1, a2, a5, a4⟩, fun t ⟨ht0, ht1, hc, hx⟩ => ?_⟩
    obtain ⟨⟨e1, -, -⟩, hs, -⟩ := param t ht0 ht1
    rw [hc, hx, e1, hs]

/-!
## Part 2. General S-unit and ABC height-bound template
-/

private lemma rat_add_one_num_den (q : ℚ) :
    (q + 1).num = q.num + (q.den : ℤ) ∧ (q + 1).den = q.den := by
  have hcop : Nat.Coprime (q.num + (q.den : ℤ)).natAbs q.den := by
    have h1 : Int.gcd (q.num + (q.den : ℤ)) (q.den : ℤ) = Int.gcd q.num (q.den : ℤ) := by
      simp
    change Int.gcd (q.num + (q.den : ℤ)) (q.den : ℤ) = 1
    rw [h1]
    exact q.reduced
  have hq : q + 1 = ((q.num + (q.den : ℤ)) : ℚ) / (q.den : ℚ) := by
    have hden0 : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_nz
    field_simp [hden0]
    have hnd := Rat.mul_den_eq_num q
    push_cast
    linarith
  let r : ℚ := { num := q.num + (q.den : ℤ), den := q.den, den_nz := q.den_nz, reduced := hcop }
  have hr : q + 1 = r := hq.trans (by simpa [r] using Rat.num_div_den r)
  rw [hr]
  exact ⟨rfl, rfl⟩

private lemma prod_le_prod_of_subset_primes {T S : Finset ℕ} (hTS : T ⊆ S)
    (hS : ∀ p ∈ S, Nat.Prime p) :
    ∏ p ∈ T, p ≤ ∏ p ∈ S, p := by
  have h1 : ∀ p ∈ S, 1 ≤ p := fun p hp => (hS p hp).one_lt.le
  rw [← Finset.prod_sdiff hTS]
  exact Nat.le_mul_of_pos_left _ (Finset.prod_pos fun p hp => (hS p (Finset.sdiff_subset hp)).pos)

private lemma part2_template :
    ABCConjecture →
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
        ∀ (S : Finset ℕ), (∀ p ∈ S, Nat.Prime p) →
          ∀ q : ℚ, IsSUnit S q → IsSUnit S (q + 1) →
            (max (max q.num.natAbs q.den) (q.num + (q.den : ℤ)).natAbs : ℝ) ≤
              C * ((∏ p ∈ S, p : ℕ) : ℝ) ^ (1 + ε) ∧
            logHeight q ≤ (1 + ε) * (∑ p ∈ S, Real.log (p : ℝ)) + Real.log C := by
  intro hABC ε hε
  obtain ⟨C, hCpos, hC⟩ := hABC ε hε
  refine ⟨C, hCpos, fun S hS q hq hq1 => ?_⟩
  obtain ⟨hq0, hqnum_sub, hqden_sub⟩ := hq
  obtain ⟨hq10, hq1num_sub, _⟩ := hq1
  obtain ⟨hnum1, _⟩ := rat_add_one_num_den q
  rw [hnum1] at hq1num_sub
  set a : ℤ := q.num
  set b : ℤ := (q.den : ℤ)
  set c : ℤ := a + b
  have ha0 : a ≠ 0 := Rat.num_ne_zero.mpr hq0
  have hb0 : b ≠ 0 := Int.natCast_ne_zero.mpr q.den_nz
  have hc0 : c ≠ 0 := by
    have := Rat.num_ne_zero.mpr hq10
    rwa [hnum1] at this
  have hgcd : Int.gcd a b = 1 := q.reduced
  have habc_sub : (a.natAbs * b.natAbs * c.natAbs).primeFactors ⊆ S := by
    intro p hp
    have hprime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
    have hdvd : p ∣ a.natAbs * b.natAbs * c.natAbs := Nat.dvd_of_mem_primeFactors hp
    rcases hprime.dvd_mul.mp hdvd with hab | hc_dvd
    · rcases hprime.dvd_mul.mp hab with ha_dvd | hb_dvd
      · exact hqnum_sub (Nat.mem_primeFactors.mpr ⟨hprime, ha_dvd, Int.natAbs_ne_zero.mpr ha0⟩)
      · have hb_eq : b.natAbs = q.den := Int.natAbs_natCast q.den
        rw [hb_eq] at hb_dvd
        exact hqden_sub (Nat.mem_primeFactors.mpr ⟨hprime, hb_dvd, q.den_nz⟩)
    · exact hq1num_sub (Nat.mem_primeFactors.mpr ⟨hprime, hc_dvd, Int.natAbs_ne_zero.mpr hc0⟩)
  have hrad_le : radical (a.natAbs * b.natAbs * c.natAbs) ≤ ∏ p ∈ S, p :=
    prod_le_prod_of_subset_primes habc_sub hS
  have habc := hC a b c ha0 hb0 hc0 rfl hgcd
  have hb_eq : b.natAbs = q.den := Int.natAbs_natCast q.den
  rw [hb_eq] at habc
  have hpow_le : (radical (a.natAbs * q.den * c.natAbs) : ℝ) ^ (1 + ε) ≤
      ((∏ p ∈ S, p : ℕ) : ℝ) ^ (1 + ε) := by
    rw [← hb_eq]
    exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hrad_le) (by linarith)
  have hmult : (max (max q.num.natAbs q.den) (q.num + (q.den : ℤ)).natAbs : ℝ) ≤
      C * ((∏ p ∈ S, p : ℕ) : ℝ) ^ (1 + ε) := by
    have h1 := mul_le_mul_of_nonneg_left hpow_le hCpos.le
    exact le_trans habc h1
  refine ⟨hmult, ?_⟩
  have hmax_pos : (0 : ℝ) < max (q.num.natAbs : ℝ) (q.den : ℝ) := by
    have : (0 : ℝ) < (q.den : ℝ) := by exact_mod_cast q.pos
    exact lt_of_lt_of_le this (le_max_right _ _)
  have hmax_le : max (q.num.natAbs : ℝ) (q.den : ℝ) ≤
      (max (max q.num.natAbs q.den) (q.num + (q.den : ℤ)).natAbs : ℝ) :=
    le_max_left _ _
  have hprod_pos : (0 : ℝ) < ((∏ p ∈ S, p : ℕ) : ℝ) := by
    exact_mod_cast Finset.prod_pos fun p hp => (hS p hp).pos
  have hlog_le : logHeight q ≤ Real.log (C * ((∏ p ∈ S, p : ℕ) : ℝ) ^ (1 + ε)) :=
    Real.log_le_log hmax_pos (le_trans hmax_le hmult)
  have hlog_rhs : Real.log (C * ((∏ p ∈ S, p : ℕ) : ℝ) ^ (1 + ε)) =
      (1 + ε) * (∑ p ∈ S, Real.log (p : ℝ)) + Real.log C := by
    rw [Real.log_mul hCpos.ne' (Real.rpow_pos_of_pos hprod_pos _).ne',
      Real.log_rpow hprod_pos, Nat.cast_prod,
      Real.log_prod fun p hp => by exact_mod_cast (hS p hp).ne_zero]
    ring
  linarith

/-!
## Part 3. Period-3 exact denominator, S-unit forcing, and ABC height bound
-/

private lemma cT_den_exact (t : ℚ) (ht0 : t ≠ 0) (ht1 : t ≠ -1) :
    (cT t).den = 4 * t.num.natAbs ^ 2 * t.den ^ 2 * (t.num + (t.den : ℤ)).natAbs ^ 2 := by
  set a : ℤ := t.num
  set b : ℤ := (t.den : ℤ)
  have ha0 : a ≠ 0 := Rat.num_ne_zero.mpr ht0
  have hb0 : b ≠ 0 := Int.natCast_ne_zero.mpr t.den_nz
  have hab0 : a + b ≠ 0 := by
    intro h0
    apply ht1
    have hnd := Rat.mul_den_eq_num t
    have : t * (t.den : ℚ) = -(t.den : ℚ) := by
      rw [hnd]
      have : (a : ℚ) = -(b : ℚ) := by exact_mod_cast eq_neg_of_add_eq_zero_left h0
      exact this
    have hden0 : (t.den : ℚ) ≠ 0 := by exact_mod_cast t.den_nz
    exact mul_right_cancel₀ hden0 (by linarith)
  let N : ℤ := -(a ^ 6 + 2 * a ^ 5 * b + 4 * a ^ 4 * b ^ 2 + 8 * a ^ 3 * b ^ 3 +
    9 * a ^ 2 * b ^ 4 + 4 * a * b ^ 5 + b ^ 6)
  let D : ℕ := 4 * a.natAbs ^ 2 * t.den ^ 2 * (a + b).natAbs ^ 2
  have hD_pos : 0 < D := by
    dsimp only [D]
    have h1 : 0 < a.natAbs := Int.natAbs_pos.mpr ha0
    have h2 : 0 < t.den := t.pos
    have h3 : 0 < (a + b).natAbs := Int.natAbs_pos.mpr hab0
    positivity
  have hD_cast : (D : ℤ) = 4 * a ^ 2 * b ^ 2 * (a + b) ^ 2 := by
    dsimp only [D, b]
    push_cast
    simp only [sq_abs]
  have hcT_eq : cT t = (N : ℚ) / (D : ℚ) := by
    have ht_eq : t = (a : ℚ) / (b : ℚ) := by
      have hden0 : (t.den : ℚ) ≠ 0 := by exact_mod_cast t.den_nz
      dsimp only [a, b]
      push_cast
      rw [eq_div_iff hden0]
      exact Rat.mul_den_eq_num t
    have hD_Q : (D : ℚ) = 4 * (a : ℚ) ^ 2 * (b : ℚ) ^ 2 * ((a : ℚ) + (b : ℚ)) ^ 2 := by
      have := congrArg (Int.cast (R := ℚ)) hD_cast
      simpa using this
    have haQ : (a : ℚ) ≠ 0 := by exact_mod_cast ha0
    have hbQ : (b : ℚ) ≠ 0 := by exact_mod_cast hb0
    have habQ : (a : ℚ) + (b : ℚ) ≠ 0 := by exact_mod_cast hab0
    have ht1' : t + 1 ≠ 0 := fun e => ht1 (by linarith)
    unfold cT
    rw [ht_eq, hD_Q]
    dsimp only [N]
    push_cast
    field_simp [haQ, hbQ, habQ]
  have hcop : Nat.Coprime N.natAbs D := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne1
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne1
    have hpN : (p : ℤ) ∣ N := Int.natCast_dvd.mpr (dvd_trans hpdvd (Nat.gcd_dvd_left _ _))
    have hpD : p ∣ D := dvd_trans hpdvd (Nat.gcd_dvd_right _ _)
    have hcop_ab : Nat.Coprime a.natAbs t.den := t.reduced
    have hprimeZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have hp_cases : p = 2 ∨ (p : ℤ) ∣ a ∨ (p : ℤ) ∣ b ∨ (p : ℤ) ∣ (a + b) := by
      dsimp only [D] at hpD
      rcases hp.dvd_mul.mp hpD with h1 | h2
      · rcases hp.dvd_mul.mp h1 with h3 | h4
        · rcases hp.dvd_mul.mp h3 with h5 | h6
          · left
            have : p ∣ 2 ^ 2 := by simpa using h5
            exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow this)
          · right; left
            exact Int.natCast_dvd.mpr (hp.dvd_of_dvd_pow h6)
        · right; right; left
          exact Int.natCast_dvd_natCast.mpr (hp.dvd_of_dvd_pow h4)
      · right; right; right
        exact Int.natCast_dvd.mpr (hp.dvd_of_dvd_pow h2)
    rcases hp_cases with rfl | hpa | hpb | hpab
    · have h2N : (2 : ℤ) ∣ N := hpN
      have hN0 : (N : ZMod 2) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd N 2).mpr h2N
      have hnot_both : ¬ ((a : ZMod 2) = 0 ∧ (b : ZMod 2) = 0) := by
        rintro ⟨h2a, h2b⟩
        have ha2 : (2 : ℤ) ∣ a := (ZMod.intCast_zmod_eq_zero_iff_dvd a 2).mp h2a
        have hb2 : (2 : ℤ) ∣ b := (ZMod.intCast_zmod_eq_zero_iff_dvd b 2).mp h2b
        have hd : 2 ∣ Nat.gcd a.natAbs t.den :=
          Nat.dvd_gcd (Int.natCast_dvd.mp ha2) (Int.natCast_dvd_natCast.mp hb2)
        rw [hcop_ab.gcd_eq_one] at hd
        omega
      dsimp only [N] at hN0
      push_cast at hN0
      have hdec : ∀ x y : ZMod 2,
          -(x ^ 6 + 2 * x ^ 5 * y + 4 * x ^ 4 * y ^ 2 + 8 * x ^ 3 * y ^ 3 +
            9 * x ^ 2 * y ^ 4 + 4 * x * y ^ 5 + y ^ 6) = 0 → x = 0 ∧ y = 0 := by decide
      exact hnot_both (hdec (a : ZMod 2) (b : ZMod 2) hN0)
    · have hNb : (p : ℤ) ∣ b ^ 6 := by
        have hdecomp : b ^ 6 = -N - a * (a ^ 5 + 2 * a ^ 4 * b + 4 * a ^ 3 * b ^ 2 +
            8 * a ^ 2 * b ^ 3 + 9 * a * b ^ 4 + 4 * b ^ 5) := by dsimp only [N]; ring
        rw [hdecomp]
        exact dvd_sub (dvd_neg.mpr hpN) (dvd_mul_of_dvd_left hpa _)
      have hpb : (p : ℤ) ∣ b := hprimeZ.dvd_of_dvd_pow hNb
      have hd : p ∣ Nat.gcd a.natAbs t.den :=
        Nat.dvd_gcd (Int.natCast_dvd.mp hpa) (Int.natCast_dvd_natCast.mp hpb)
      rw [hcop_ab.gcd_eq_one] at hd
      exact hp.not_dvd_one hd
    · have hNa : (p : ℤ) ∣ a ^ 6 := by
        have hdecomp : a ^ 6 = -N - b * (2 * a ^ 5 + 4 * a ^ 4 * b + 8 * a ^ 3 * b ^ 2 +
            9 * a ^ 2 * b ^ 3 + 4 * a * b ^ 4 + b ^ 5) := by dsimp only [N]; ring
        rw [hdecomp]
        exact dvd_sub (dvd_neg.mpr hpN) (dvd_mul_of_dvd_left hpb _)
      have hpa : (p : ℤ) ∣ a := hprimeZ.dvd_of_dvd_pow hNa
      have hd : p ∣ Nat.gcd a.natAbs t.den :=
        Nat.dvd_gcd (Int.natCast_dvd.mp hpa) (Int.natCast_dvd_natCast.mp hpb)
      rw [hcop_ab.gcd_eq_one] at hd
      exact hp.not_dvd_one hd
    · have hNa : (p : ℤ) ∣ a ^ 6 := by
        have hdecomp : a ^ 6 = -N - (a + b) * (b ^ 5 + 3 * a * b ^ 4 + 6 * a ^ 2 * b ^ 3 +
            2 * a ^ 3 * b ^ 2 + 2 * a ^ 4 * b) := by dsimp only [N]; ring
        rw [hdecomp]
        exact dvd_sub (dvd_neg.mpr hpN) (dvd_mul_of_dvd_left hpab _)
      have hpa : (p : ℤ) ∣ a := hprimeZ.dvd_of_dvd_pow hNa
      have hpb : (p : ℤ) ∣ b := by
        have : b = (a + b) - a := by ring
        rw [this]
        exact dvd_sub hpab hpa
      have hd : p ∣ Nat.gcd a.natAbs t.den :=
        Nat.dvd_gcd (Int.natCast_dvd.mp hpa) (Int.natCast_dvd_natCast.mp hpb)
      rw [hcop_ab.gcd_eq_one] at hd
      exact hp.not_dvd_one hd
  let r : ℚ := { num := N, den := D, den_nz := hD_pos.ne', reduced := hcop }
  have hr : cT t = r := hcT_eq.trans (Rat.num_div_den r)
  rw [hr]

private lemma part3_period3_abc :
    (∀ c x₀ : ℚ, Function.minimalPeriod (f c) x₀ = 3 →
      let t := x₀ + f c x₀
      c.den = 4 * t.num.natAbs ^ 2 * t.den ^ 2 * (t.num + (t.den : ℤ)).natAbs ^ 2 ∧
      IsSUnit c.den.primeFactors t ∧
      IsSUnit c.den.primeFactors (t + 1)) ∧
    (ABCConjecture →
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
        ∀ c x₀ : ℚ, Function.minimalPeriod (f c) x₀ = 3 →
          let t := x₀ + f c x₀
          (max (max t.num.natAbs t.den) (t.num + (t.den : ℤ)).natAbs : ℝ) ≤
            C * (radical c.den : ℝ) ^ (1 + ε) ∧
          logHeight t ≤
            (1 + ε) * (∑ p ∈ c.den.primeFactors, Real.log (p : ℝ)) + Real.log C) := by
  have hforce : ∀ c x₀ : ℚ, Function.minimalPeriod (f c) x₀ = 3 →
      let t := x₀ + f c x₀
      c.den = 4 * t.num.natAbs ^ 2 * t.den ^ 2 * (t.num + (t.den : ℤ)).natAbs ^ 2 ∧
      IsSUnit c.den.primeFactors t ∧
      IsSUnit c.den.primeFactors (t + 1) := by
    intro c x₀ hper
    obtain ⟨ht0, ht1, -, -, hc_eq⟩ := alg c x₀ hper
    set t := x₀ + f c x₀
    have hden : c.den = 4 * t.num.natAbs ^ 2 * t.den ^ 2 * (t.num + (t.den : ℤ)).natAbs ^ 2 := by
      rw [hc_eq]
      exact cT_den_exact t ht0 ht1
    have ht1' : t + 1 ≠ 0 := fun e => ht1 (by linarith)
    have hsub_num : t.num.natAbs.primeFactors ⊆ c.den.primeFactors := by
      intro p hp
      have hprime := Nat.prime_of_mem_primeFactors hp
      have hdvd := Nat.dvd_of_mem_primeFactors hp
      refine Nat.mem_primeFactors.mpr ⟨hprime, ?_, c.den_nz⟩
      rw [hden]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow hdvd (by decide)) _) _) _
    have hsub_den : t.den.primeFactors ⊆ c.den.primeFactors := by
      intro p hp
      have hprime := Nat.prime_of_mem_primeFactors hp
      have hdvd := Nat.dvd_of_mem_primeFactors hp
      refine Nat.mem_primeFactors.mpr ⟨hprime, ?_, c.den_nz⟩
      rw [hden]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow hdvd (by decide)) _) _
    have hsub_add : (t.num + (t.den : ℤ)).natAbs.primeFactors ⊆ c.den.primeFactors := by
      intro p hp
      have hprime := Nat.prime_of_mem_primeFactors hp
      have hdvd := Nat.dvd_of_mem_primeFactors hp
      refine Nat.mem_primeFactors.mpr ⟨hprime, ?_, c.den_nz⟩
      rw [hden]
      exact dvd_mul_of_dvd_right (dvd_pow hdvd (by decide)) _
    obtain ⟨hnum1, hden1⟩ := rat_add_one_num_den t
    refine ⟨hden, ⟨ht0, hsub_num, hsub_den⟩, ⟨ht1', ?_, ?_⟩⟩
    · rwa [hnum1]
    · rwa [hden1]
  refine ⟨hforce, fun hABC ε hε => ?_⟩
  obtain ⟨C, hCpos, hC⟩ := part2_template hABC ε hε
  refine ⟨C, hCpos, fun c x₀ hper => ?_⟩
  obtain ⟨_, hs_t, hs_t1⟩ := hforce c x₀ hper
  have hS_prime : ∀ p ∈ c.den.primeFactors, Nat.Prime p := fun p hp =>
    Nat.prime_of_mem_primeFactors hp
  exact hC c.den.primeFactors hS_prime (x₀ + f c x₀) hs_t hs_t1

/-!
## Part 4. Intrinsic (u, v)-plane characterization of the 3-periodic locus isolating the ghost curve
-/

private lemma part4_ghost_curve :
    (∀ u v : ℚ,
      (∃ c x₀ : ℚ, (f c)^[3] x₀ = x₀ ∧ x₀ + f c x₀ = u ∧ x₀ + f c (f c x₀) = v) ↔
        (u = v ∨ (u ≠ 0 ∧ v * (1 + u) + 1 = 0))) ∧
    (∀ c x₀ : ℚ, (f c)^[3] x₀ = x₀ →
      (f c x₀ = x₀ ↔ x₀ + f c x₀ = x₀ + f c (f c x₀)) ∧
      (Function.minimalPeriod (f c) x₀ = 3 ↔
        (x₀ + f c x₀ ≠ 0 ∧ (x₀ + f c (f c x₀)) * (1 + (x₀ + f c x₀)) + 1 = 0))) ∧
    (∀ u : ℚ, u * (1 + u) + 1 ≠ 0) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hdisj : ∀ u : ℚ, u * (1 + u) + 1 ≠ 0 := fun u h => by
    nlinarith [sq_nonneg (u + 1 / 2)]
  have hbranch : ∀ c x₀ : ℚ, (f c)^[3] x₀ = x₀ →
      (f c x₀ = x₀ ↔ x₀ + f c x₀ = x₀ + f c (f c x₀)) ∧
      (Function.minimalPeriod (f c) x₀ = 3 ↔
        (x₀ + f c x₀ ≠ 0 ∧ (x₀ + f c (f c x₀)) * (1 + (x₀ + f c x₀)) + 1 = 0)) := by
    intro c x₀ hper
    have hfix_iff : f c x₀ = x₀ ↔ x₀ + f c x₀ = x₀ + f c (f c x₀) := by
      constructor
      · intro hfix
        rw [hfix, hfix]
      · intro huv
        have hx12 : f c x₀ = f c (f c x₀) := add_left_cancel huv
        have h3 : f c (f c (f c x₀)) = x₀ := by
          simpa [Function.iterate_succ_apply'] using hper
        rw [← hx12, ← hx12] at h3
        exact h3
    refine ⟨hfix_iff, ?_⟩
    constructor
    · intro hmp
      obtain ⟨hu0, hu1, hv_eq⟩ := part1_parent.1 c x₀ hmp
      have hu1' : 1 + (x₀ + f c x₀) ≠ 0 := fun e => hu1 (by linarith)
      refine ⟨hu0, ?_⟩
      have hmul : (x₀ + f c (f c x₀)) * (1 + (x₀ + f c x₀)) = -1 := by
        rw [hv_eq, div_mul_cancel₀ _ hu1']
      linarith
    · rintro ⟨_, hhyp⟩
      refine Function.minimalPeriod_eq_prime hper ?_
      intro hfix
      have huv : x₀ + f c x₀ = x₀ + f c (f c x₀) := hfix_iff.mp hfix
      rw [← huv] at hhyp
      exact hdisj (x₀ + f c x₀) hhyp
  refine ⟨fun u v => ?_, hbranch, hdisj⟩
  constructor
  · rintro ⟨c, x₀, hper, rfl, rfl⟩
    by_cases hfix : f c x₀ = x₀
    · left
      exact (hbranch c x₀ hper).1.mp hfix
    · right
      exact (hbranch c x₀ hper).2.mp (Function.minimalPeriod_eq_prime hper hfix)
  · rintro (rfl | ⟨hu0, hhyp⟩)
    · refine ⟨u / 2 - (u / 2) ^ 2, u / 2, ?_, ?_, ?_⟩
      · have hfix : f (u / 2 - (u / 2) ^ 2) (u / 2) = u / 2 := by unfold f; ring
        simp [Function.iterate_succ_apply', hfix]
      · unfold f; ring
      · unfold f; ring
    · have hu1 : u ≠ -1 := fun e => by rw [e] at hhyp; norm_num at hhyp
      obtain ⟨⟨e1, e2, e3⟩, hs, _⟩ := param u hu0 hu1
      refine ⟨cT u, x0T u, ?_, ?_, ?_⟩
      · show f (cT u) (f (cT u) (f (cT u) (x0T u))) = x0T u
        rw [e1, e2, e3]
      · rw [e1]; exact hs
      · rw [e1, e2]
        have hu1' : 1 + u ≠ 0 := fun e => hu1 (by linarith)
        have hu1'' : u + 1 ≠ 0 := by rwa [add_comm]
        have hv_eq : v = -1 / (1 + u) := by
          rw [eq_div_iff hu1']
          linarith
        rw [hv_eq]
        unfold x0T x2T
        field_simp [hu0, hu1', hu1'']
        ring

end OMA.S_arxiv_2610_39820_c2_Proof

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_39820_c2.main :=
  ⟨OMA.S_arxiv_2610_39820_c2_Proof.part1_parent,
   OMA.S_arxiv_2610_39820_c2_Proof.part2_template,
   OMA.S_arxiv_2610_39820_c2_Proof.part3_period3_abc,
   OMA.S_arxiv_2610_39820_c2_Proof.part4_ghost_curve⟩
