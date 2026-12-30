import OMAStatements.S_mo_406448_c2

open OMA.S_mo_406448_c2
open Filter

namespace MO406448C2Proof

/-! ### Part 1: Exact boundary formula on the imaginary axis -/

private lemma ne_neg_nat_of_im_pos {w : ℂ} (hw : 0 < w.im) : ∀ m : ℕ, w ≠ -(m : ℂ) := by
  intro m h
  have him : w.im = (-(m : ℂ)).im := congrArg Complex.im h
  simp at him
  linarith

private lemma norm_Gamma_mul_I_sq {y : ℝ} (hy : 0 < y) :
    ‖Complex.Gamma ((y : ℂ) * Complex.I)‖ ^ 2 = Real.pi / (y * Real.sinh (Real.pi * y)) := by
  set w : ℂ := (y : ℂ) * Complex.I with hw_def
  have hw_ne : w ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hy.ne') Complex.I_ne_zero
  have hneg_ne : -w ≠ 0 := neg_ne_zero.mpr hw_ne
  have hrefl := Complex.Gamma_mul_Gamma_one_sub w
  have h1sub : (1 : ℂ) - w = -w + 1 := by ring
  have hadd : Complex.Gamma (1 - w) = -w * Complex.Gamma (-w) := by
    rw [h1sub, Complex.Gamma_add_one (-w) hneg_ne]
  have hconj_w : starRingEnd ℂ w = -w := by
    rw [hw_def, map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring
  have hgamma_neg : Complex.Gamma (-w) = starRingEnd ℂ (Complex.Gamma w) := by
    rw [← hconj_w, Complex.Gamma_conj]
  have hsin : Complex.sin ((Real.pi : ℂ) * w) = (Real.sinh (Real.pi * y) : ℂ) * Complex.I := by
    have hmul : (Real.pi : ℂ) * w = ((Real.pi * y : ℝ) : ℂ) * Complex.I := by
      rw [hw_def, Complex.ofReal_mul]
      ring
    rw [hmul, Complex.sin_mul_I, Complex.ofReal_sinh]
  have hsinh_pos : 0 < Real.sinh (Real.pi * y) :=
    Real.sinh_pos_iff.mpr (mul_pos Real.pi_pos hy)
  have hnorm_eq := congrArg norm hrefl
  rw [hadd, hgamma_neg, hsin] at hnorm_eq
  simp only [norm_mul, norm_neg, norm_div, Complex.norm_conj, Complex.norm_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs, hw_def, abs_of_pos hy, abs_of_pos Real.pi_pos,
    abs_of_pos hsinh_pos] at hnorm_eq
  have hy_ne : y ≠ 0 := hy.ne'
  have hsinh_ne : Real.sinh (Real.pi * y) ≠ 0 := hsinh_pos.ne'
  have hsq : y * ‖Complex.Gamma w‖ ^ 2 = Real.pi / Real.sinh (Real.pi * y) := by
    rw [hw_def]
    linarith [show ‖Complex.Gamma ((y : ℂ) * Complex.I)‖ *
      (y * ‖Complex.Gamma ((y : ℂ) * Complex.I)‖) =
      y * ‖Complex.Gamma ((y : ℂ) * Complex.I)‖ ^ 2 by ring]
  field_simp [hy_ne, hsinh_ne] at hsq ⊢
  linarith

private lemma part1 :
    ∀ t₁ t₂ : ℝ, 0 < t₁ → 0 < t₂ →
      ‖complexBeta (↑t₁ * Complex.I) (↑t₂ * Complex.I)‖ =
        Real.sqrt (Real.pi * (1 / t₁ + 1 / t₂) *
          (Real.cosh (Real.pi * t₁) / Real.sinh (Real.pi * t₁) +
           Real.cosh (Real.pi * t₂) / Real.sinh (Real.pi * t₂))) := by
  intro t₁ t₂ ht₁ ht₂
  have ht12 : 0 < t₁ + t₂ := add_pos ht₁ ht₂
  have hs1 : 0 < Real.sinh (Real.pi * t₁) := Real.sinh_pos_iff.mpr (mul_pos Real.pi_pos ht₁)
  have hs2 : 0 < Real.sinh (Real.pi * t₂) := Real.sinh_pos_iff.mpr (mul_pos Real.pi_pos ht₂)
  have hsum_I : (t₁ : ℂ) * Complex.I + (t₂ : ℂ) * Complex.I = ((t₁ + t₂ : ℝ) : ℂ) * Complex.I := by
    rw [Complex.ofReal_add]
    ring
  have hsq :
      ‖complexBeta ((t₁ : ℂ) * Complex.I) ((t₂ : ℂ) * Complex.I)‖ ^ 2 =
        Real.pi * (1 / t₁ + 1 / t₂) *
          (Real.cosh (Real.pi * t₁) / Real.sinh (Real.pi * t₁) +
           Real.cosh (Real.pi * t₂) / Real.sinh (Real.pi * t₂)) := by
    rw [complexBeta, hsum_I, norm_div, norm_mul, div_pow, mul_pow,
      norm_Gamma_mul_I_sq ht₁, norm_Gamma_mul_I_sq ht₂, norm_Gamma_mul_I_sq ht12]
    have hsinh_add :
        Real.sinh (Real.pi * (t₁ + t₂)) =
          Real.sinh (Real.pi * t₁) * Real.cosh (Real.pi * t₂) +
          Real.cosh (Real.pi * t₁) * Real.sinh (Real.pi * t₂) := by
      rw [mul_add, Real.sinh_add]
    rw [hsinh_add]
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    have ht1_ne : t₁ ≠ 0 := ht₁.ne'
    have ht2_ne : t₂ ≠ 0 := ht₂.ne'
    have ht12_ne : t₁ + t₂ ≠ 0 := ht12.ne'
    have hs1_ne : Real.sinh (Real.pi * t₁) ≠ 0 := hs1.ne'
    have hs2_ne : Real.sinh (Real.pi * t₂) ≠ 0 := hs2.ne'
    field_simp [hpi, ht1_ne, ht2_ne, ht12_ne, hs1_ne, hs2_ne]
    ring
  rw [← Real.sqrt_sq (norm_nonneg _), hsq]

/-! ### Part 2: Pointwise strict bound via Euler product (`Complex.GammaSeq`) -/

private lemma factor_lt_one {n x y t₁ t₂ : ℝ}
    (hn : 0 ≤ n) (hx : 0 < x) (hy : 0 < y) (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) :
    ((n ^ 2 + t₁ ^ 2) * (n ^ 2 + t₂ ^ 2) * ((n + x + y) ^ 2 + (t₁ + t₂) ^ 2)) /
      (((n + x) ^ 2 + t₁ ^ 2) * ((n + y) ^ 2 + t₂ ^ 2) * (n ^ 2 + (t₁ + t₂) ^ 2)) < 1 := by
  have hden : 0 < ((n + x) ^ 2 + t₁ ^ 2) * ((n + y) ^ 2 + t₂ ^ 2) * (n ^ 2 + (t₁ + t₂) ^ 2) := by
    positivity
  rw [div_lt_one hden, ← sub_pos]
  have hdiff :
      ((n + x) ^ 2 + t₁ ^ 2) * ((n + y) ^ 2 + t₂ ^ 2) * (n ^ 2 + (t₁ + t₂) ^ 2) -
        (n ^ 2 + t₁ ^ 2) * (n ^ 2 + t₂ ^ 2) * ((n + x + y) ^ 2 + (t₁ + t₂) ^ 2) =
      (x * t₂ ^ 2 - y * t₁ ^ 2) ^ 2 +
      x ^ 2 * y ^ 2 * (t₁ + t₂) ^ 2 +
      2 * t₁ * t₂ * (y ^ 2 * t₁ ^ 2 + x ^ 2 * t₂ ^ 2) +
      2 * n * (x + y) * x * y * (t₁ + t₂) ^ 2 +
      2 * n * (y * t₁ ^ 3 * (t₁ + 2 * t₂) + x * t₂ ^ 3 * (t₂ + 2 * t₁)) +
      n ^ 2 * (x ^ 2 * y ^ 2 + y ^ 2 * t₁ * (t₁ + 2 * t₂) + x ^ 2 * t₂ * (t₂ + 2 * t₁) +
        2 * x * y * (t₁ ^ 2 + t₂ ^ 2 + 4 * t₁ * t₂)) +
      2 * n ^ 3 * (x * y * (x + y) + y * t₁ * (t₁ + 2 * t₂) + x * t₂ * (t₂ + 2 * t₁)) +
      2 * n ^ 4 * x * y := by ring
  rw [hdiff]
  positivity

private noncomputable def betaSeq (w₁ w₂ : ℂ) (N : ℕ) : ℂ :=
  Complex.GammaSeq w₁ N * Complex.GammaSeq w₂ N / Complex.GammaSeq (w₁ + w₂) N

private lemma norm_add_nat_sq (w : ℂ) (n : ℕ) :
    ‖w + (n : ℂ)‖ ^ 2 = ((n : ℝ) + w.re) ^ 2 + w.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.natCast_re, Complex.add_im, Complex.natCast_im, add_zero]
  ring

private lemma prod_norm_pos {w : ℂ} (hw : 0 < w.im) (N : ℕ) :
    0 < ∏ j ∈ Finset.range (N + 1), ‖w + (j : ℂ)‖ := by
  apply Finset.prod_pos
  intro j _
  apply norm_pos_iff.mpr
  intro h
  have him := congrArg Complex.im h
  simp at him
  linarith

private lemma norm_betaSeq_sq_eq (w₁ w₂ : ℂ) {N : ℕ} (hN : 1 ≤ N)
    (hw₁ : 0 < w₁.im) (hw₂ : 0 < w₂.im) :
    ‖betaSeq w₁ w₂ N‖ ^ 2 =
      ((N.factorial : ℝ) ^ 2) *
        ∏ j ∈ Finset.range (N + 1),
          ((((j : ℝ) + w₁.re + w₂.re) ^ 2 + (w₁.im + w₂.im) ^ 2) /
            ((((j : ℝ) + w₁.re) ^ 2 + w₁.im ^ 2) * (((j : ℝ) + w₂.re) ^ 2 + w₂.im ^ 2))) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hN)
  have hfac_pos : (0 : ℝ) < (N.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos N
  have hw12 : 0 < (w₁ + w₂).im := by simp; linarith
  have hnorm_GS : ∀ w : ℂ,
      ‖Complex.GammaSeq w N‖ =
        (N : ℝ) ^ w.re * (N.factorial : ℝ) / ∏ j ∈ Finset.range (N + 1), ‖w + (j : ℂ)‖ := by
    intro w
    unfold Complex.GammaSeq
    rw [norm_div, norm_mul, ← Complex.ofReal_natCast N,
      Complex.norm_cpow_eq_rpow_re_of_pos hN_pos w, Complex.norm_natCast, norm_prod]
  have hP1 := prod_norm_pos hw₁ N
  have hP2 := prod_norm_pos hw₂ N
  have hP12 := prod_norm_pos hw12 N
  have hrpow1 : 0 < (N : ℝ) ^ w₁.re := Real.rpow_pos_of_pos hN_pos w₁.re
  have hrpow2 : 0 < (N : ℝ) ^ w₂.re := Real.rpow_pos_of_pos hN_pos w₂.re
  have hrpow12 : (N : ℝ) ^ (w₁ + w₂).re = (N : ℝ) ^ w₁.re * (N : ℝ) ^ w₂.re := by
    rw [Complex.add_re, Real.rpow_add hN_pos]
  have hnorm_beta :
      ‖betaSeq w₁ w₂ N‖ =
        (N.factorial : ℝ) *
          ((∏ j ∈ Finset.range (N + 1), ‖w₁ + w₂ + (j : ℂ)‖) /
           ((∏ j ∈ Finset.range (N + 1), ‖w₁ + (j : ℂ)‖) *
            (∏ j ∈ Finset.range (N + 1), ‖w₂ + (j : ℂ)‖))) := by
    unfold betaSeq
    rw [norm_div, norm_mul, hnorm_GS w₁, hnorm_GS w₂, hnorm_GS (w₁ + w₂), hrpow12]
    field_simp [hP1.ne', hP2.ne', hP12.ne', hrpow1.ne', hrpow2.ne', hfac_pos.ne']
  rw [hnorm_beta, mul_pow, div_pow, mul_pow, ← Finset.prod_pow, ← Finset.prod_pow,
    ← Finset.prod_pow, ← Finset.prod_mul_distrib, ← Finset.prod_div_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  rw [norm_add_nat_sq w₁ j, norm_add_nat_sq w₂ j, norm_add_nat_sq (w₁ + w₂) j,
    Complex.add_re, Complex.add_im]
  ring_nf

private lemma tendsto_betaSeq {w₁ w₂ : ℂ} (hw : 0 < (w₁ + w₂).im) :
    Tendsto (betaSeq w₁ w₂) atTop (nhds (complexBeta w₁ w₂)) := by
  unfold betaSeq complexBeta
  exact ((Complex.GammaSeq_tendsto_Gamma w₁).mul (Complex.GammaSeq_tendsto_Gamma w₂)).div
    (Complex.GammaSeq_tendsto_Gamma (w₁ + w₂))
    (Complex.Gamma_ne_zero (ne_neg_nat_of_im_pos hw))

private lemma part2 :
    ∀ s z : ℂ, InRegion s z →
      ‖complexBeta s z‖ < ‖complexBeta (↑s.im * Complex.I) (↑z.im * Complex.I)‖ := by
  intro s z hreg
  rcases hreg with ⟨hs_re0, _, hz_re0, _, hs_im, hz_im⟩
  set s₀ : ℂ := (s.im : ℂ) * Complex.I with hs₀_def
  set z₀ : ℂ := (z.im : ℂ) * Complex.I with hz₀_def
  have hs_im_pos : 0 < s.im := by linarith
  have hz_im_pos : 0 < z.im := by linarith
  have hs₀_re : s₀.re = 0 := by simp [hs₀_def]
  have hz₀_re : z₀.re = 0 := by simp [hz₀_def]
  have hs₀_im : s₀.im = s.im := by simp [hs₀_def]
  have hz₀_im : z₀.im = z.im := by simp [hz₀_def]
  have hsz_im : 0 < (s + z).im := by simp; linarith
  have hs₀z₀_im : 0 < (s₀ + z₀).im := by simp [hs₀_im, hz₀_im]; linarith
  let P : ℝ → ℝ := fun n =>
    ((n ^ 2 + s.im ^ 2) * (n ^ 2 + z.im ^ 2) * ((n + s.re + z.re) ^ 2 + (s.im + z.im) ^ 2)) /
      (((n + s.re) ^ 2 + s.im ^ 2) * ((n + z.re) ^ 2 + z.im ^ 2) * (n ^ 2 + (s.im + z.im) ^ 2))
  have hP0_lt : P 0 < 1 := factor_lt_one le_rfl hs_re0 hz_re0 hs_im_pos hz_im_pos
  have hevent : ∀ᶠ N : ℕ in atTop,
      ‖betaSeq s z N‖ ^ 2 ≤ P 0 * ‖betaSeq s₀ z₀ N‖ ^ 2 := by
    rw [eventually_atTop]
    refine ⟨1, fun N hN => ?_⟩
    rw [norm_betaSeq_sq_eq s z hN hs_im_pos hz_im_pos,
      norm_betaSeq_sq_eq s₀ z₀ hN (by rwa [hs₀_im]) (by rwa [hz₀_im]),
      hs₀_re, hz₀_re, hs₀_im, hz₀_im]
    have hprod_eq :
        (∏ j ∈ Finset.range (N + 1),
            ((((j : ℝ) + s.re + z.re) ^ 2 + (s.im + z.im) ^ 2) /
              ((((j : ℝ) + s.re) ^ 2 + s.im ^ 2) * (((j : ℝ) + z.re) ^ 2 + z.im ^ 2)))) =
        (∏ j ∈ Finset.range (N + 1), P (j : ℝ)) *
          (∏ j ∈ Finset.range (N + 1),
            ((((j : ℝ) + 0 + 0) ^ 2 + (s.im + z.im) ^ 2) /
              ((((j : ℝ) + 0) ^ 2 + s.im ^ 2) * (((j : ℝ) + 0) ^ 2 + z.im ^ 2)))) := by
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro j _
      dsimp only [P]
      simp only [add_zero]
      have hd1 : (j : ℝ) ^ 2 + s.im ^ 2 ≠ 0 := by positivity
      have hd2 : (j : ℝ) ^ 2 + z.im ^ 2 ≠ 0 := by positivity
      have hd12 : (j : ℝ) ^ 2 + (s.im + z.im) ^ 2 ≠ 0 := by positivity
      have he1 : ((j : ℝ) + s.re) ^ 2 + s.im ^ 2 ≠ 0 := by positivity
      have he2 : ((j : ℝ) + z.re) ^ 2 + z.im ^ 2 ≠ 0 := by positivity
      field_simp [hd1, hd2, hd12, he1, he2]
    have hP_le : ∏ j ∈ Finset.range (N + 1), P (j : ℝ) ≤ P 0 := by
      rw [Finset.prod_range_succ']
      have hrest : ∏ j ∈ Finset.range N, P (((j + 1 : ℕ) : ℝ)) ≤ 1 := by
        apply Finset.prod_le_one
        · intro j _
          dsimp only [P]
          positivity
        · intro j _
          exact (factor_lt_one (Nat.cast_nonneg _) hs_re0 hz_re0 hs_im_pos hz_im_pos).le
      have hP0_nn : 0 ≤ P 0 := by
        dsimp only [P]
        positivity
      have hmul := mul_le_mul_of_nonneg_right hrest hP0_nn
      simpa using hmul
    have hprod0_nn :
        0 ≤ ∏ j ∈ Finset.range (N + 1),
          ((((j : ℝ) + 0 + 0) ^ 2 + (s.im + z.im) ^ 2) /
            ((((j : ℝ) + 0) ^ 2 + s.im ^ 2) * (((j : ℝ) + 0) ^ 2 + z.im ^ 2))) := by
      apply Finset.prod_nonneg
      intro j _
      positivity
    rw [hprod_eq]
    calc
      (N.factorial : ℝ) ^ 2 *
          ((∏ j ∈ Finset.range (N + 1), P (j : ℝ)) *
            ∏ j ∈ Finset.range (N + 1),
              ((((j : ℝ) + 0 + 0) ^ 2 + (s.im + z.im) ^ 2) /
                ((((j : ℝ) + 0) ^ 2 + s.im ^ 2) * (((j : ℝ) + 0) ^ 2 + z.im ^ 2))))
          ≤ (N.factorial : ℝ) ^ 2 *
              (P 0 *
                ∏ j ∈ Finset.range (N + 1),
                  ((((j : ℝ) + 0 + 0) ^ 2 + (s.im + z.im) ^ 2) /
                    ((((j : ℝ) + 0) ^ 2 + s.im ^ 2) * (((j : ℝ) + 0) ^ 2 + z.im ^ 2)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hP_le hprod0_nn) (by positivity)
      _ = P 0 *
            ((N.factorial : ℝ) ^ 2 *
              ∏ j ∈ Finset.range (N + 1),
                ((((j : ℝ) + 0 + 0) ^ 2 + (s.im + z.im) ^ 2) /
                  ((((j : ℝ) + 0) ^ 2 + s.im ^ 2) * (((j : ℝ) + 0) ^ 2 + z.im ^ 2)))) := by ring
  have htend1 : Tendsto (fun N => ‖betaSeq s z N‖ ^ 2) atTop (nhds (‖complexBeta s z‖ ^ 2)) :=
    ((tendsto_betaSeq hsz_im).norm).pow 2
  have htend2 :
      Tendsto (fun N => P 0 * ‖betaSeq s₀ z₀ N‖ ^ 2) atTop
        (nhds (P 0 * ‖complexBeta s₀ z₀‖ ^ 2)) :=
    (((tendsto_betaSeq hs₀z₀_im).norm).pow 2).const_mul (P 0)
  have hsq_le : ‖complexBeta s z‖ ^ 2 ≤ P 0 * ‖complexBeta s₀ z₀‖ ^ 2 :=
    le_of_tendsto_of_tendsto htend1 htend2 hevent
  have hbeta0_ne : complexBeta s₀ z₀ ≠ 0 := by
    unfold complexBeta
    exact div_ne_zero
      (mul_ne_zero (Complex.Gamma_ne_zero (ne_neg_nat_of_im_pos (by rwa [hs₀_im])))
                   (Complex.Gamma_ne_zero (ne_neg_nat_of_im_pos (by rwa [hz₀_im]))))
      (Complex.Gamma_ne_zero (ne_neg_nat_of_im_pos hs₀z₀_im))
  have hnorm0_pos : 0 < ‖complexBeta s₀ z₀‖ := norm_pos_iff.mpr hbeta0_ne
  have hsq_lt : ‖complexBeta s z‖ ^ 2 < ‖complexBeta s₀ z₀‖ ^ 2 := by
    have hmul_lt : P 0 * ‖complexBeta s₀ z₀‖ ^ 2 < 1 * ‖complexBeta s₀ z₀‖ ^ 2 :=
      mul_lt_mul_of_pos_right hP0_lt (pow_pos hnorm0_pos 2)
    linarith
  nlinarith [norm_nonneg (complexBeta s z), hnorm0_pos]

/-! ### Part 3: Uniform sharp upper bound -/

private lemma coth_strictAnti {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    Real.cosh b / Real.sinh b < Real.cosh a / Real.sinh a := by
  have hb : 0 < b := lt_trans ha hab
  have hsa : 0 < Real.sinh a := Real.sinh_pos_iff.mpr ha
  have hsb : 0 < Real.sinh b := Real.sinh_pos_iff.mpr hb
  have hsba : 0 < Real.sinh (b - a) := Real.sinh_pos_iff.mpr (sub_pos.mpr hab)
  rw [Real.sinh_sub] at hsba
  rw [div_lt_div_iff₀ hsb hsa]
  linarith

private lemma part3 :
    ∀ s z : ℂ, InRegion s z → ‖complexBeta s z‖ < sharpBound := by
  intro s z hreg
  have hpt := part2 s z hreg
  rcases hreg with ⟨_, _, _, _, hs_im, hz_im⟩
  have ht₁ : 0 < s.im := by linarith
  have ht₂ : 0 < z.im := by linarith
  have hbd := part1 s.im z.im ht₁ ht₂
  have hinv1 : 1 / s.im < 1 / 10 := one_div_lt_one_div_of_lt (by norm_num) hs_im
  have hinv2 : 1 / z.im < 1 / 10 := one_div_lt_one_div_of_lt (by norm_num) hz_im
  have hpi10 : 0 < 10 * Real.pi := by positivity
  have hcoth1 :
      Real.cosh (Real.pi * s.im) / Real.sinh (Real.pi * s.im) <
        Real.cosh (10 * Real.pi) / Real.sinh (10 * Real.pi) :=
    coth_strictAnti hpi10 (by nlinarith [Real.pi_pos])
  have hcoth2 :
      Real.cosh (Real.pi * z.im) / Real.sinh (Real.pi * z.im) <
        Real.cosh (10 * Real.pi) / Real.sinh (10 * Real.pi) :=
    coth_strictAnti hpi10 (by nlinarith [Real.pi_pos])
  have hcoth_pos1 : 0 < Real.cosh (Real.pi * s.im) / Real.sinh (Real.pi * s.im) :=
    div_pos (Real.cosh_pos _) (Real.sinh_pos_iff.mpr (mul_pos Real.pi_pos ht₁))
  have hcoth_pos2 : 0 < Real.cosh (Real.pi * z.im) / Real.sinh (Real.pi * z.im) :=
    div_pos (Real.cosh_pos _) (Real.sinh_pos_iff.mpr (mul_pos Real.pi_pos ht₂))
  have hrad_le :
      Real.pi * (1 / s.im + 1 / z.im) *
          (Real.cosh (Real.pi * s.im) / Real.sinh (Real.pi * s.im) +
           Real.cosh (Real.pi * z.im) / Real.sinh (Real.pi * z.im)) ≤
        (2 * Real.pi / 5) * (Real.cosh (10 * Real.pi) / Real.sinh (10 * Real.pi)) := by
    have h2 : 1 / s.im + 1 / z.im ≤ 1 / 5 := by linarith
    have h3 : 0 < Real.cosh (Real.pi * s.im) / Real.sinh (Real.pi * s.im) +
        Real.cosh (Real.pi * z.im) / Real.sinh (Real.pi * z.im) := add_pos hcoth_pos1 hcoth_pos2
    have h4 : Real.cosh (Real.pi * s.im) / Real.sinh (Real.pi * s.im) +
        Real.cosh (Real.pi * z.im) / Real.sinh (Real.pi * z.im) ≤
        2 * (Real.cosh (10 * Real.pi) / Real.sinh (10 * Real.pi)) := by linarith
    have hmul :
        (1 / s.im + 1 / z.im) *
          (Real.cosh (Real.pi * s.im) / Real.sinh (Real.pi * s.im) +
           Real.cosh (Real.pi * z.im) / Real.sinh (Real.pi * z.im)) ≤
        (1 / 5 : ℝ) * (2 * (Real.cosh (10 * Real.pi) / Real.sinh (10 * Real.pi))) :=
      mul_le_mul h2 h4 h3.le (by norm_num)
    have hpi_mul := mul_le_mul_of_nonneg_left hmul Real.pi_pos.le
    calc
      Real.pi * (1 / s.im + 1 / z.im) *
          (Real.cosh (Real.pi * s.im) / Real.sinh (Real.pi * s.im) +
           Real.cosh (Real.pi * z.im) / Real.sinh (Real.pi * z.im))
          = Real.pi * ((1 / s.im + 1 / z.im) *
              (Real.cosh (Real.pi * s.im) / Real.sinh (Real.pi * s.im) +
               Real.cosh (Real.pi * z.im) / Real.sinh (Real.pi * z.im))) := by ring
      _ ≤ Real.pi * ((1 / 5 : ℝ) * (2 * (Real.cosh (10 * Real.pi) / Real.sinh (10 * Real.pi)))) :=
            hpi_mul
      _ = (2 * Real.pi / 5) * (Real.cosh (10 * Real.pi) / Real.sinh (10 * Real.pi)) := by ring
  have hle_sharp : ‖complexBeta (↑s.im * Complex.I) (↑z.im * Complex.I)‖ ≤ sharpBound := by
    rw [hbd, sharpBound]
    exact Real.sqrt_le_sqrt hrad_le
  exact lt_of_lt_of_le hpt hle_sharp

/-! ### Part 4: Sharpness (exact supremum) -/

private lemma part4 :
    ∀ ε : ℝ, 0 < ε → ∃ s z : ℂ, InRegion s z ∧ sharpBound - ε < ‖complexBeta s z‖ := by
  intro ε hε
  set w₀ : ℂ := ((10 : ℝ) : ℂ) * Complex.I with hw₀_def
  have hw₀_im : 0 < w₀.im := by simp [hw₀_def]
  have hw₀2_im : 0 < (w₀ + w₀).im := by simp [hw₀_def]
  have hval : ‖complexBeta w₀ w₀‖ = sharpBound := by
    rw [hw₀_def, part1 10 10 (by norm_num) (by norm_num), sharpBound]
    congr 1
    rw [show Real.pi * 10 = 10 * Real.pi by ring]
    ring
  have hcont_g1 : ContinuousAt Complex.Gamma w₀ :=
    (Complex.differentiableAt_Gamma w₀ (ne_neg_nat_of_im_pos hw₀_im)).continuousAt
  have hcont_g2 : ContinuousAt (fun w : ℂ => Complex.Gamma (w + w)) w₀ := by
    have hadd : ContinuousAt (fun w : ℂ => w + w) w₀ := continuousAt_id.add continuousAt_id
    have hG2 : ContinuousAt Complex.Gamma (w₀ + w₀) :=
      (Complex.differentiableAt_Gamma (w₀ + w₀) (ne_neg_nat_of_im_pos hw₀2_im)).continuousAt
    exact ContinuousAt.comp (g := Complex.Gamma) (f := fun w : ℂ => w + w) hG2 hadd
  have hne_g2 : Complex.Gamma (w₀ + w₀) ≠ 0 :=
    Complex.Gamma_ne_zero (ne_neg_nat_of_im_pos hw₀2_im)
  have hcont_beta : ContinuousAt (fun w : ℂ => complexBeta w w) w₀ := by
    unfold complexBeta
    exact (hcont_g1.mul hcont_g1).div hcont_g2 hne_g2
  have hcont_norm : ContinuousAt (fun w : ℂ => ‖complexBeta w w‖) w₀ := hcont_beta.norm
  rw [Metric.continuousAt_iff] at hcont_norm
  obtain ⟨δ, hδ, hclose⟩ := hcont_norm ε hε
  set r : ℝ := min (1 / 2) (δ / 4) with hr_def
  have hr_pos : 0 < r := lt_min (by norm_num) (by linarith)
  have hr_le_half : r ≤ 1 / 2 := min_le_left _ _
  have hr_le_delta : r ≤ δ / 4 := min_le_right _ _
  set w : ℂ := (r : ℂ) + ((10 + r : ℝ) : ℂ) * Complex.I with hw_def
  have hreg : InRegion w w := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [hw_def] <;> linarith
  have hdist : dist w w₀ < δ := by
    rw [dist_eq_norm]
    have hsub : w - w₀ = (r : ℂ) + (r : ℂ) * Complex.I := by
      rw [hw_def, hw₀_def, Complex.ofReal_add]
      ring
    rw [hsub]
    calc
      ‖(r : ℂ) + (r : ℂ) * Complex.I‖ ≤ ‖(r : ℂ)‖ + ‖(r : ℂ) * Complex.I‖ :=
        norm_add_le _ _
      _ = r + r := by
          simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos]
      _ < δ := by linarith
  have hlt := hclose hdist
  rw [Real.dist_eq, hval] at hlt
  refine ⟨w, w, hreg, ?_⟩
  have := (abs_lt.mp hlt).1
  linarith

end MO406448C2Proof

theorem OMA.solution : type_of% @OMA.S_mo_406448_c2.main :=
  ⟨MO406448C2Proof.part1, MO406448C2Proof.part2, MO406448C2Proof.part3, MO406448C2Proof.part4⟩
