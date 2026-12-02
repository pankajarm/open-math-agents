import OMAStatements.S_mo_426454
import Mathlib

open OMA.S_mo_426454 MeasureTheory Set

private lemma norm_sq_eq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_426454.main := by
  constructor
  · intro z hz
    have hns_pos : 0 < z.re ^ 2 + z.im ^ 2 := by
      have : 0 < ‖z‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hz)
      rwa [norm_sq_eq] at this
    have hns_ne : z.re ^ 2 + z.im ^ 2 ≠ 0 := hns_pos.ne'
    refine ⟨2 * z.re / (z.re ^ 2 + z.im ^ 2), 2 * z.im / (z.re ^ 2 + z.im ^ 2), ?_, ?_, ?_⟩
    · have hfun : (fun t : ℝ => u (z + t)) = fun t : ℝ => Real.log ((z.re + t) ^ 2 + z.im ^ 2) := by
        funext t
        simp [u, norm_sq_eq]
      rw [hfun]
      have h1 : HasDerivAt (fun t : ℝ => (z.re + t) ^ 2 + z.im ^ 2) (2 * z.re) 0 := by
        have ha : HasDerivAt (fun t : ℝ => z.re + t) 1 0 :=
          (hasDerivAt_id (0 : ℝ)).const_add z.re
        have hb := (ha.pow 2).add_const (z.im ^ 2)
        have heq : ((2 : ℕ) : ℝ) * (z.re + 0) ^ (2 - 1) * 1 = 2 * z.re := by norm_num
        rwa [heq] at hb
      have h2 := h1.log (by simpa using hns_ne)
      simpa using h2
    · have hfun : (fun t : ℝ => u (z + t * Complex.I)) =
          fun t : ℝ => Real.log (z.re ^ 2 + (z.im + t) ^ 2) := by
        funext t
        simp [u, norm_sq_eq]
      rw [hfun]
      have h1 : HasDerivAt (fun t : ℝ => z.re ^ 2 + (z.im + t) ^ 2) (2 * z.im) 0 := by
        have ha : HasDerivAt (fun t : ℝ => z.im + t) 1 0 :=
          (hasDerivAt_id (0 : ℝ)).const_add z.im
        have hb := (ha.pow 2).const_add (z.re ^ 2)
        have heq : ((2 : ℕ) : ℝ) * (z.im + 0) ^ (2 - 1) * 1 = 2 * z.im := by norm_num
        rwa [heq] at hb
      have h2 := h1.log (by simpa using hns_ne)
      simpa using h2
    · apply Complex.ext
      · simp only [Complex.div_ofNat_re, Complex.sub_re, Complex.ofReal_re, Complex.mul_re,
          Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.inv_re, Complex.normSq_apply]
        field_simp [hns_ne]
        ring
      · simp only [Complex.div_ofNat_im, Complex.sub_im, Complex.ofReal_im, Complex.mul_im,
          Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.inv_im, Complex.normSq_apply]
        field_simp [hns_ne]
        ring
  · intro r hr hmem
    have hlt_top : eLpNorm (fun z : ℂ => z⁻¹) 2 (volume.restrict (Metric.ball (0 : ℂ) r)) < ⊤ :=
      hmem.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)] at hlt_top
    simp only [ENNReal.toReal_ofNat] at hlt_top
    have hint_lt_top : ∫⁻ z in Metric.ball (0 : ℂ) r, ‖z⁻¹‖ₑ ^ (2 : ℝ) ∂volume < ⊤ := by
      by_contra htop
      push Not at htop
      have heq : ∫⁻ z in Metric.ball (0 : ℂ) r, ‖z⁻¹‖ₑ ^ (2 : ℝ) ∂volume = ⊤ :=
        top_le_iff.mp htop
      rw [heq] at hlt_top
      simp [ENNReal.top_rpow_of_pos] at hlt_top
    let Q : ℕ → Set ℂ := fun n =>
      Complex.measurableEquivRealProd ⁻¹'
        (Ioo (r / 2 ^ (n + 1)) (r / 2 ^ n) ×ˢ Ioo 0 (r / 2 ^ (n + 1)))
    have hQ_meas : ∀ n, MeasurableSet (Q n) := fun n =>
      (measurableSet_Ioo.prod measurableSet_Ioo).preimage Complex.measurableEquivRealProd.measurable
    have hQ_sub : ∀ n ≥ 1, Q n ⊆ Metric.ball (0 : ℂ) r := by
      intro n hn z hz
      simp only [Q, mem_preimage, mem_prod, mem_Ioo, Complex.measurableEquivRealProd_apply] at hz
      rw [Metric.mem_ball, dist_zero_right]
      have h2n : (2 : ℝ) ≤ 2 ^ n := by
        have : (2 : ℝ) ^ 1 ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn
        simpa using this
      have h2n1 : (4 : ℝ) ≤ 2 ^ (n + 1) := by
        rw [pow_succ]; linarith
      have hre : |z.re| < r / 2 := by
        rw [abs_of_pos (lt_trans (div_pos hr (by positivity)) hz.1.1)]
        exact lt_of_lt_of_le hz.1.2 (div_le_div_of_nonneg_left hr.le (by positivity) h2n)
      have him : |z.im| < r / 4 := by
        rw [abs_of_pos hz.2.1]
        exact lt_of_lt_of_le hz.2.2 (div_le_div_of_nonneg_left hr.le (by positivity) h2n1)
      have hsq : ‖z‖ ^ 2 < r ^ 2 := by
        rw [norm_sq_eq]
        have h1 : z.re ^ 2 < (r / 2) ^ 2 := by nlinarith [abs_lt.mp hre]
        have h2 : z.im ^ 2 < (r / 4) ^ 2 := by nlinarith [abs_lt.mp him]
        nlinarith
      nlinarith [norm_nonneg z]
    have hQ_disj : Pairwise (fun i j => Disjoint (Q i) (Q j)) := by
      intro i j hij
      rw [Set.disjoint_left]
      intro z hzi hzj
      simp only [Q, mem_preimage, mem_prod, mem_Ioo, Complex.measurableEquivRealProd_apply] at hzi hzj
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have hle : (2 : ℝ) ^ (i + 1) ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) hlt
        have hdiv : r / 2 ^ j ≤ r / 2 ^ (i + 1) :=
          div_le_div_of_nonneg_left hr.le (by positivity) hle
        linarith [hzi.1.1, hzj.1.2]
      · have hle : (2 : ℝ) ^ (j + 1) ≤ 2 ^ i := pow_le_pow_right₀ (by norm_num) hgt
        have hdiv : r / 2 ^ i ≤ r / 2 ^ (j + 1) :=
          div_le_div_of_nonneg_left hr.le (by positivity) hle
        linarith [hzj.1.1, hzi.1.2]
    have hQ_vol : ∀ n : ℕ, volume (Q n) = ENNReal.ofReal (r ^ 2 / 4 ^ (n + 1)) := by
      intro n
      have hpres := Complex.volume_preserving_equiv_real_prod
      dsimp only [Q]
      rw [hpres.measure_preimage (measurableSet_Ioo.prod measurableSet_Ioo).nullMeasurableSet]
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]
      rw [← ENNReal.ofReal_mul (sub_nonneg.mpr (div_le_div_of_nonneg_left hr.le (by positivity)
        (pow_le_pow_right₀ (by norm_num) (Nat.le_succ n))))]
      congr 1
      have hsub : r / 2 ^ n - r / 2 ^ (n + 1) = r / 2 ^ (n + 1) := by
        rw [pow_succ]; ring
      rw [hsub, sub_zero]
      have h4 : (2 : ℝ) ^ (n + 1) * 2 ^ (n + 1) = 4 ^ (n + 1) := by
        rw [← mul_pow]; norm_num
      field_simp
      linarith [h4]
    have hQ_int : ∀ n ≥ 1, ENNReal.ofReal (1 / 8) ≤ ∫⁻ z in Q n, ‖z⁻¹‖ₑ ^ (2 : ℝ) ∂volume := by
      intro n _
      have hbound : ∀ z ∈ Q n, ENNReal.ofReal (4 ^ n / (2 * r ^ 2)) ≤ ‖z⁻¹‖ₑ ^ (2 : ℝ) := by
        intro z hz
        simp only [Q, mem_preimage, mem_prod, mem_Ioo, Complex.measurableEquivRealProd_apply] at hz
        have hz_pos : 0 < ‖z‖ := by
          have : 0 < z.re := lt_trans (div_pos hr (by positivity)) hz.1.1
          have : 0 < ‖z‖ ^ 2 := by rw [norm_sq_eq]; positivity
          nlinarith [norm_nonneg z]
        have hsq_le : ‖z‖ ^ 2 ≤ 2 * r ^ 2 / 4 ^ n := by
          rw [norm_sq_eq]
          have h1 : 0 < z.re := lt_trans (div_pos hr (by positivity)) hz.1.1
          have h2 : z.im < r / 2 ^ n :=
            lt_of_lt_of_le hz.2.2 (div_le_div_of_nonneg_left hr.le (by positivity)
              (pow_le_pow_right₀ (by norm_num) (Nat.le_succ n)))
          have h3 : z.re ^ 2 ≤ (r / 2 ^ n) ^ 2 := by nlinarith [hz.1.2]
          have h4 : z.im ^ 2 ≤ (r / 2 ^ n) ^ 2 := by nlinarith [hz.2.1]
          have h4n : ((2 : ℝ) ^ n) ^ 2 = 4 ^ n := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
          rw [div_pow, h4n] at h3 h4
          have h2r : 2 * r ^ 2 / 4 ^ n = r ^ 2 / 4 ^ n + r ^ 2 / 4 ^ n := by ring
          linarith
        have hinv : 4 ^ n / (2 * r ^ 2) ≤ (‖z⁻¹‖) ^ 2 := by
          rw [norm_inv, inv_pow, le_inv_comm₀ (by positivity) (sq_pos_of_pos hz_pos)]
          calc ‖z‖ ^ 2 ≤ 2 * r ^ 2 / 4 ^ n := hsq_le
            _ = (4 ^ n / (2 * r ^ 2))⁻¹ := by field_simp
        have hen : ‖z⁻¹‖ₑ = ENNReal.ofReal ‖z⁻¹‖ := (ofReal_norm z⁻¹).symm
        rw [hen, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
            ← ENNReal.ofReal_pow (norm_nonneg _)]
        exact ENNReal.ofReal_le_ofReal hinv
      calc ENNReal.ofReal (1 / 8)
          = ENNReal.ofReal (4 ^ n / (2 * r ^ 2)) * ENNReal.ofReal (r ^ 2 / 4 ^ (n + 1)) := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            congr 1
            rw [pow_succ]
            field_simp [hr.ne']
            ring
        _ = ENNReal.ofReal (4 ^ n / (2 * r ^ 2)) * volume (Q n) := by rw [hQ_vol n]
        _ = ∫⁻ _ in Q n, ENNReal.ofReal (4 ^ n / (2 * r ^ 2)) ∂volume := by
            rw [setLIntegral_const]
        _ ≤ ∫⁻ z in Q n, ‖z⁻¹‖ₑ ^ (2 : ℝ) ∂volume :=
            setLIntegral_mono_ae' (hQ_meas n) (Filter.Eventually.of_forall hbound)
    have hsum_le : ∀ N : ℕ, (N : ENNReal) * ENNReal.ofReal (1 / 8) ≤
        ∫⁻ z in Metric.ball (0 : ℂ) r, ‖z⁻¹‖ₑ ^ (2 : ℝ) ∂volume := by
      intro N
      have hsub : (⋃ n ∈ Finset.Icc 1 N, Q n) ⊆ Metric.ball (0 : ℂ) r := by
        intro z hz
        simp only [mem_iUnion] at hz
        rcases hz with ⟨n, hn, hzn⟩
        exact hQ_sub n (Finset.mem_Icc.mp hn).1 hzn
      calc (N : ENNReal) * ENNReal.ofReal (1 / 8)
          = ∑ _n ∈ Finset.Icc 1 N, ENNReal.ofReal (1 / 8) := by
            rw [Finset.sum_const, Nat.card_Icc]
            simp
        _ ≤ ∑ n ∈ Finset.Icc 1 N, ∫⁻ z in Q n, ‖z⁻¹‖ₑ ^ (2 : ℝ) ∂volume :=
            Finset.sum_le_sum fun n hn => hQ_int n (Finset.mem_Icc.mp hn).1
        _ = ∫⁻ z in ⋃ n ∈ Finset.Icc 1 N, Q n, ‖z⁻¹‖ₑ ^ (2 : ℝ) ∂volume := by
            rw [lintegral_biUnion_finset (fun i _ j _ hij => hQ_disj hij) (fun n _ => hQ_meas n)]
        _ ≤ ∫⁻ z in Metric.ball (0 : ℂ) r, ‖z⁻¹‖ₑ ^ (2 : ℝ) ∂volume :=
            lintegral_mono_set hsub
    set I : ENNReal := ∫⁻ z in Metric.ball (0 : ℂ) r, ‖z⁻¹‖ₑ ^ (2 : ℝ) ∂volume
    have hI8 : I * 8 ≠ ⊤ := ENNReal.mul_ne_top hint_lt_top.ne (by norm_num)
    obtain ⟨M, hM⟩ := ENNReal.exists_nat_gt hI8
    have hle := hsum_le M
    have h8 : ENNReal.ofReal (1 / 8) * 8 = 1 := by
      rw [show (8 : ENNReal) = ENNReal.ofReal 8 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
      norm_num
    have hcontra : (M : ENNReal) ≤ I * 8 := by
      calc (M : ENNReal) = (M : ENNReal) * (ENNReal.ofReal (1 / 8) * 8) := by rw [h8, mul_one]
        _ = ((M : ENNReal) * ENNReal.ofReal (1 / 8)) * 8 := by rw [mul_assoc]
        _ ≤ I * 8 := by gcongr
    exact not_lt_of_ge hcontra hM
