import OMAStatements.S_mo_269404
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

noncomputable section

namespace OMA.S_mo_269404

open Set MeasureTheory Filter Topology

private lemma disk_eq_of_neg {t : ℝ} (ht : t < 0) :
    disk t = Real.sqrt (1 + t ^ 2) + t := by
  unfold disk
  have hderiv : ∀ r ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun x => Real.sqrt (x ^ 2 + t ^ 2)) (r / Real.sqrt (r ^ 2 + t ^ 2)) r := by
    intro r _
    have hpos : r ^ 2 + t ^ 2 ≠ 0 := by nlinarith
    have h1 : HasDerivAt (fun x : ℝ => x ^ 2 + t ^ 2) (2 * r) r := by
      simpa using (hasDerivAt_pow 2 r).add_const (t ^ 2)
    have h2 := h1.sqrt hpos
    convert h2 using 1
    field_simp
  have hcont : ContinuousOn (fun r : ℝ => r / Real.sqrt (r ^ 2 + t ^ 2)) (uIcc 0 1) := by
    apply ContinuousOn.div continuousOn_id
    · exact ((continuous_pow 2).add continuous_const).sqrt.continuousOn
    · intro r _
      exact ne_of_gt (Real.sqrt_pos.mpr (by nlinarith))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable)]
  simp only [one_pow, zero_pow (by norm_num : 2 ≠ 0), zero_add, Real.sqrt_sq_eq_abs, abs_of_neg ht]
  ring

private lemma cpow_neg_half_of_pos {x : ℝ} (hx : 0 < x) :
    ((x : ℂ) ^ (-(1 / 2 : ℂ))) = ((1 / Real.sqrt x : ℝ) : ℂ) := by
  have h1 : ((x : ℂ) ^ (-(1 / 2 : ℂ))) = ((x ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
    rw [show (-(1 / 2 : ℂ)) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow (le_of_lt hx)]
  rw [h1]
  congr 1
  rw [Real.rpow_neg (le_of_lt hx), ← Real.sqrt_eq_rpow, one_div]

private lemma cpow_half_of_pos {x : ℝ} (hx : 0 < x) :
    ((x : ℂ) ^ ((1 / 2 : ℂ))) = ((Real.sqrt x : ℝ) : ℂ) := by
  have h1 : ((x : ℂ) ^ ((1 / 2 : ℂ))) = ((x ^ ((1 / 2 : ℝ)) : ℝ) : ℂ) := by
    rw [show ((1 / 2 : ℂ)) = (((1 / 2 : ℝ) : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow (le_of_lt hx)]
  rw [h1]
  congr 1
  exact (Real.sqrt_eq_rpow x).symm

private lemma re_quad_pos {R : ℝ} (hR : 1 ≤ R) {z : ℂ}
    (hz_re : -(1 / (4 * R)) < z.re) (hz_im : |z.im| < 1 / 2)
    (y : Box R) :
    1 / 4 < (z ^ 2 + 2 * z * (y.val.1 : ℂ) + (y.val.2 : ℂ)).re := by
  have hy1_lo : 0 ≤ y.val.1 := y.property.1.1
  have hy1_hi : y.val.1 ≤ R := y.property.2.1
  have hy2_lo : 1 ≤ y.val.2 := y.property.1.2
  have hre : (z ^ 2 + 2 * z * (y.val.1 : ℂ) + (y.val.2 : ℂ)).re =
      z.re ^ 2 - z.im ^ 2 + 2 * z.re * y.val.1 + y.val.2 := by
    simp [sq, Complex.add_re, Complex.mul_re]
  rw [hre]
  have him2 : z.im ^ 2 < 1 / 4 := by
    have h1 : z.im ^ 2 = |z.im| ^ 2 := (sq_abs z.im).symm
    rw [h1]
    nlinarith [abs_nonneg z.im]
  have hterm : -(1 / 2) ≤ 2 * z.re * y.val.1 := by
    by_cases h : 0 ≤ z.re
    · have : 0 ≤ 2 * z.re * y.val.1 := by positivity
      linarith
    · push Not at h
      have h1 : -(1 / (4 * R)) * R ≤ z.re * y.val.1 := by nlinarith
      have h2 : -(1 / (4 * R)) * R = -(1 / 4) := by field_simp
      linarith
  nlinarith

private lemma norm_cpow_neg_three_halves_le {w : ℂ} (hw : 1 / 4 < w.re) :
    ‖w ^ (-(3 / 2 : ℂ))‖ ≤ 8 * Real.exp (3 / 2 * Real.pi) := by
  have hw0 : w ≠ 0 := by
    intro h; rw [h, Complex.zero_re] at hw; linarith
  have hnorm_ge : 1 / 4 ≤ ‖w‖ := le_trans (le_of_lt hw) (Complex.re_le_norm w)
  have hnorm_pos : 0 < ‖w‖ := by linarith
  rw [Complex.norm_cpow_of_ne_zero hw0]
  have hre_exp : (-(3 / 2 : ℂ)).re = -(3 / 2 : ℝ) := by norm_num
  have him_exp : (-(3 / 2 : ℂ)).im = 0 := by norm_num
  rw [hre_exp, him_exp, mul_zero, Real.exp_zero, div_one]
  have hpow : ‖w‖ ^ (-(3 / 2 : ℝ)) ≤ (1 / 4 : ℝ) ^ (-(3 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (by norm_num) hnorm_ge (by norm_num)
  have hval : (1 / 4 : ℝ) ^ (-(3 / 2 : ℝ)) = 8 := by
    rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv]
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
    rw [h4, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hexp : 1 ≤ Real.exp (3 / 2 * Real.pi) := Real.one_le_exp (by positivity)
  nlinarith [Real.rpow_nonneg (le_of_lt hnorm_pos) (-(3 / 2 : ℝ))]

end OMA.S_mo_269404

theorem OMA.solution : type_of% @OMA.S_mo_269404.main := by
  open OMA.S_mo_269404 Set MeasureTheory Filter Topology in
  intro R hR μ _ V a hV ha
  rintro ⟨c, hc, hconst⟩
  let ε : ℝ := 1 / (4 * R)
  have hε : 0 < ε := by positivity
  let U : Set ℂ := {z : ℂ | -ε < z.re ∧ |z.im| < 1 / 2}
  have hU_open : IsOpen U := by
    have h1 : IsOpen {z : ℂ | -ε < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have h2 : IsOpen {z : ℂ | |z.im| < 1 / 2} :=
      isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
    exact h1.inter h2
  have hU_convex : Convex ℝ U := by
    intro x hx y hy u v hu hv huv
    refine ⟨?_, ?_⟩
    · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      have hx1 : -ε < x.re := hx.1
      have hy1 : -ε < y.re := hy.1
      by_cases hu0 : u = 0
      · subst hu0
        have hv1 : v = 1 := by linarith
        subst hv1
        linarith
      · have hu_pos : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
        nlinarith
    · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero]
      have hx2 : |x.im| < 1 / 2 := hx.2
      have hy2 : |y.im| < 1 / 2 := hy.2
      calc |u * x.im + v * y.im|
          ≤ |u * x.im| + |v * y.im| := abs_add_le _ _
        _ = u * |x.im| + v * |y.im| := by rw [abs_mul, abs_mul, abs_of_nonneg hu, abs_of_nonneg hv]
        _ < u * (1 / 2) + v * (1 / 2) := by
            by_cases hu0 : u = 0
            · subst hu0
              have hv1 : v = 1 := by linarith
              subst hv1
              linarith
            · have hu_pos : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
              nlinarith
        _ = 1 / 2 := by linarith
  let F : ℂ → Box R → ℂ := fun z y =>
    (z ^ 2 + 2 * z * (y.val.1 : ℂ) + (y.val.2 : ℂ)) ^ (-(1 / 2 : ℂ))
  let F' : ℂ → Box R → ℂ := fun z y =>
    -(z + (y.val.1 : ℂ)) * (z ^ 2 + 2 * z * (y.val.1 : ℂ) + (y.val.2 : ℂ)) ^ (-(3 / 2 : ℂ))
  let G : ℂ → ℂ := fun z =>
    (∫ y, F z y ∂μ) + (c : ℂ) * ((1 + z ^ 2) ^ ((1 / 2 : ℂ)) + z)
  have hG_diff : DifferentiableOn ℂ G U := by
    intro z₀ hz₀
    -- 1. Differentiability of the integral at z₀
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU_open z₀ hz₀
    have hF_meas : ∀ᶠ z in 𝓝 z₀, AEStronglyMeasurable (F z) μ := by
      filter_upwards [Metric.ball_mem_nhds z₀ hr] with z hz
      have hcont : Continuous (F z) := by
        apply Continuous.cpow
        · exact ((continuous_const.add (continuous_const.mul
            (Complex.continuous_ofReal.comp (continuous_fst.comp continuous_subtype_val)))).add
            (Complex.continuous_ofReal.comp (continuous_snd.comp continuous_subtype_val)))
        · exact continuous_const
        · intro y
          exact Or.inl (by linarith [re_quad_pos hR (hball hz).1 (hball hz).2 y])
      exact hcont.aestronglyMeasurable
    have hF_int : Integrable (F z₀) μ := by
      have hcont : Continuous (F z₀) := by
        apply Continuous.cpow
        · exact ((continuous_const.add (continuous_const.mul
            (Complex.continuous_ofReal.comp (continuous_fst.comp continuous_subtype_val)))).add
            (Complex.continuous_ofReal.comp (continuous_snd.comp continuous_subtype_val)))
        · exact continuous_const
        · intro y
          exact Or.inl (by linarith [re_quad_pos hR hz₀.1 hz₀.2 y])
      have hbound : ∀ y : Box R, ‖F z₀ y‖ ≤ 2 := by
        intro y
        have hre := re_quad_pos hR hz₀.1 hz₀.2 y
        have hw0 : z₀ ^ 2 + 2 * z₀ * (y.val.1 : ℂ) + (y.val.2 : ℂ) ≠ 0 := by
          intro h; rw [h, Complex.zero_re] at hre; linarith
        rw [Complex.norm_cpow_of_ne_zero hw0]
        have hre_e : (-(1 / 2 : ℂ)).re = -(1 / 2 : ℝ) := by norm_num
        have him_e : (-(1 / 2 : ℂ)).im = 0 := by norm_num
        rw [hre_e, him_e, mul_zero, Real.exp_zero, div_one]
        have hge : 1 / 4 ≤ ‖z₀ ^ 2 + 2 * z₀ * (y.val.1 : ℂ) + (y.val.2 : ℂ)‖ :=
          le_trans (le_of_lt hre) (Complex.re_le_norm _)
        have hpow : ‖z₀ ^ 2 + 2 * z₀ * (y.val.1 : ℂ) + (y.val.2 : ℂ)‖ ^ (-(1 / 2 : ℝ)) ≤
            (1 / 4 : ℝ) ^ (-(1 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (by norm_num) hge (by norm_num)
        have hval : (1 / 4 : ℝ) ^ (-(1 / 2 : ℝ)) = 2 := by
          rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv]
          have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
          rw [h4, ← Real.rpow_mul (by norm_num)]
          norm_num
        linarith
      exact Integrable.of_bound hcont.aestronglyMeasurable 2 (ae_of_all μ hbound)
    have hF'_meas : AEStronglyMeasurable (F' z₀) μ := by
      have hcont : Continuous (F' z₀) := by
        apply Continuous.mul
        · exact (continuous_const.add
            (Complex.continuous_ofReal.comp (continuous_fst.comp continuous_subtype_val))).neg
        · apply Continuous.cpow
          · exact ((continuous_const.add (continuous_const.mul
              (Complex.continuous_ofReal.comp (continuous_fst.comp continuous_subtype_val)))).add
              (Complex.continuous_ofReal.comp (continuous_snd.comp continuous_subtype_val)))
          · exact continuous_const
          · intro y
            exact Or.inl (by linarith [re_quad_pos hR hz₀.1 hz₀.2 y])
      exact hcont.aestronglyMeasurable
    let B : ℝ := (‖z₀‖ + r + R) * (8 * Real.exp (3 / 2 * Real.pi))
    have hF'_bound : ∀ᵐ y ∂μ, ∀ z ∈ Metric.ball z₀ r, ‖F' z y‖ ≤ B := by
      apply ae_of_all μ
      intro y z hz
      have hre := re_quad_pos hR (hball hz).1 (hball hz).2 y
      have h1 : ‖-(z + (y.val.1 : ℂ))‖ ≤ ‖z₀‖ + r + R := by
        rw [norm_neg]
        have hz_norm : ‖z‖ ≤ ‖z₀‖ + r := by
          have := Metric.mem_ball.mp hz
          have hsub : ‖z‖ - ‖z₀‖ ≤ ‖z - z₀‖ := norm_sub_norm_le z z₀
          rw [Complex.dist_eq] at this
          linarith
        have hy_norm : ‖(y.val.1 : ℂ)‖ ≤ R := by
          rw [Complex.norm_real, Real.norm_of_nonneg y.property.1.1]
          exact y.property.2.1
        calc ‖z + (y.val.1 : ℂ)‖ ≤ ‖z‖ + ‖(y.val.1 : ℂ)‖ := norm_add_le _ _
          _ ≤ (‖z₀‖ + r) + R := add_le_add hz_norm hy_norm
      have h2 := norm_cpow_neg_three_halves_le hre
      dsimp [F', B]
      rw [norm_mul]
      exact mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    have hF_deriv : ∀ᵐ y ∂μ, ∀ z ∈ Metric.ball z₀ r, HasDerivAt (fun w => F w y) (F' z y) z := by
      apply ae_of_all μ
      intro y z hz
      have hre := re_quad_pos hR (hball hz).1 (hball hz).2 y
      have hq : HasDerivAt (fun w : ℂ => w ^ 2 + 2 * w * (y.val.1 : ℂ) + (y.val.2 : ℂ))
          (2 * z + 2 * (y.val.1 : ℂ)) z := by
        have h1 : HasDerivAt (fun w : ℂ => w ^ 2) (2 * z) z := by
          simpa using hasDerivAt_pow 2 z
        have h2 : HasDerivAt (fun w : ℂ => 2 * w * (y.val.1 : ℂ)) (2 * 1 * (y.val.1 : ℂ)) z :=
          ((hasDerivAt_id z).const_mul 2).mul_const (y.val.1 : ℂ)
        simpa [mul_one] using (h1.add h2).add_const (y.val.2 : ℂ)
      have hcpow := hq.cpow_const (c := -(1 / 2 : ℂ)) (Or.inl (by linarith))
      convert hcpow using 1
      dsimp [F']
      have hexp : (-(1 / 2 : ℂ)) - 1 = -(3 / 2 : ℂ) := by norm_num
      rw [hexp]
      ring
    have hint_diff : DifferentiableAt ℂ (fun z => ∫ y, F z y ∂μ) z₀ :=
      (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z₀ hr)
        hF_meas hF_int hF'_meas hF'_bound (integrable_const B) hF_deriv).2.differentiableAt
    -- 2. Differentiability of the disk term at z₀
    have hdisk_diff : DifferentiableAt ℂ (fun z => (c : ℂ) * ((1 + z ^ 2) ^ ((1 / 2 : ℂ)) + z)) z₀ := by
      have hre1 : 0 < (1 + z₀ ^ 2).re := by
        have : (1 + z₀ ^ 2).re = 1 + z₀.re ^ 2 - z₀.im ^ 2 := by
          simp [sq, Complex.add_re, Complex.mul_re]; ring
        rw [this]
        have him2 : z₀.im ^ 2 < 1 / 4 := by
          have h1 : z₀.im ^ 2 = |z₀.im| ^ 2 := (sq_abs z₀.im).symm
          rw [h1]; nlinarith [hz₀.2, abs_nonneg z₀.im]
        nlinarith
      have h1 : DifferentiableAt ℂ (fun z : ℂ => 1 + z ^ 2) z₀ :=
        (differentiableAt_const 1).add (differentiableAt_id.pow 2)
      have h2 : DifferentiableAt ℂ (fun z : ℂ => (1 + z ^ 2) ^ ((1 / 2 : ℂ))) z₀ :=
        h1.cpow_const (Or.inl hre1)
      exact (h2.add differentiableAt_id).const_mul (c : ℂ)
    exact (hint_diff.add hdisk_diff).differentiableWithinAt
  have hG_ana : AnalyticOnNhd ℂ G U := hG_diff.analyticOnNhd hU_open
  -- G equals V on Ioo (-min a ε) 0
  let δ : ℝ := min a ε
  have hδ : 0 < δ := lt_min ha hε
  let z_acc : ℂ := (-(δ / 2) : ℝ)
  have hz_acc : z_acc ∈ U := by
    refine ⟨?_, ?_⟩
    · simp only [z_acc, Complex.ofReal_re]
      have : δ ≤ ε := min_le_right a ε
      linarith
    · simp only [z_acc, Complex.ofReal_im, abs_zero]
      norm_num
  have hG_real : ∀ t : ℝ, -ε < t →
      G (t : ℂ) = ((remainder μ t + c * (Real.sqrt (1 + t ^ 2) + t) : ℝ) : ℂ) := by
    intro t ht
    dsimp [G, F, remainder]
    have h1 : ∫ y, ((t : ℂ) ^ 2 + 2 * (t : ℂ) * (y.val.1 : ℂ) + (y.val.2 : ℂ)) ^ (-(1 / 2 : ℂ)) ∂μ =
        ((∫ y, 1 / Real.sqrt (t ^ 2 + 2 * t * y.val.1 + y.val.2) ∂μ : ℝ) : ℂ) := by
      trans (∫ y, ((1 / Real.sqrt (t ^ 2 + 2 * t * y.val.1 + y.val.2) : ℝ) : ℂ) ∂μ)
      · apply integral_congr_ae
        apply ae_of_all μ
        intro y
        have hpos : 0 < t ^ 2 + 2 * t * y.val.1 + y.val.2 := by
          have hre := re_quad_pos hR (z := (t : ℂ)) (by dsimp only [ε] at ht; simpa using ht) (by simp) y
          have hreq : ((t : ℂ) ^ 2 + 2 * (t : ℂ) * (y.val.1 : ℂ) + (y.val.2 : ℂ)).re =
              t ^ 2 + 2 * t * y.val.1 + y.val.2 := by
            simp [sq, Complex.add_re, Complex.mul_re]
          linarith
        have hcast : (t : ℂ) ^ 2 + 2 * (t : ℂ) * (y.val.1 : ℂ) + (y.val.2 : ℂ) =
            ((t ^ 2 + 2 * t * y.val.1 + y.val.2 : ℝ) : ℂ) := by push_cast; ring
        dsimp only
        rw [hcast, cpow_neg_half_of_pos hpos]
      · exact integral_ofReal
    have h2 : (1 + (t : ℂ) ^ 2) ^ ((1 / 2 : ℂ)) = ((Real.sqrt (1 + t ^ 2) : ℝ) : ℂ) := by
      have hcast : (1 : ℂ) + (t : ℂ) ^ 2 = ((1 + t ^ 2 : ℝ) : ℂ) := by push_cast; ring
      rw [hcast, cpow_half_of_pos (by nlinarith)]
    rw [h1, h2]
    push_cast
    ring
  have hfreq : ∃ᶠ z in 𝓝[≠] z_acc, G z = (V : ℂ) := by
    rw [Filter.frequently_iff]
    intro s hs
    rw [mem_nhdsWithin] at hs
    obtain ⟨W, hW_open, hz_W, hW_sub⟩ := hs
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hW_open z_acc hz_W
    let t : ℝ := -(δ / 2) + min (r / 2) (δ / 4)
    have ht_ne : (t : ℂ) ≠ z_acc := by
      intro h
      have hre := congrArg Complex.re h
      simp only [z_acc, t, Complex.ofReal_re] at hre
      have : 0 < min (r / 2) (δ / 4) := lt_min (by linarith) (by linarith)
      linarith
    have ht_ball : (t : ℂ) ∈ Metric.ball z_acc r := by
      rw [Metric.mem_ball, Complex.dist_eq]
      have hsub : (t : ℂ) - z_acc = ((min (r / 2) (δ / 4) : ℝ) : ℂ) := by
        simp only [z_acc, t]; push_cast; ring
      rw [hsub, Complex.norm_real, Real.norm_of_nonneg (le_of_lt (lt_min (by linarith) (by linarith)))]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    refine ⟨(t : ℂ), hW_sub ⟨hball ht_ball, ht_ne⟩, ?_⟩
    have ht_neg : t < 0 := by
      dsimp only [t]
      have : min (r / 2) (δ / 4) ≤ δ / 4 := min_le_right _ _
      linarith
    have ht_gt_a : -a < t := by
      dsimp only [t]
      have : δ ≤ a := min_le_left a ε
      have : 0 < min (r / 2) (δ / 4) := lt_min (by linarith) (by linarith)
      linarith
    have ht_gt_ε : -ε < t := by
      dsimp only [t]
      have : δ ≤ ε := min_le_right a ε
      have : 0 < min (r / 2) (δ / 4) := lt_min (by linarith) (by linarith)
      linarith
    rw [hG_real t ht_gt_ε, ← disk_eq_of_neg ht_neg, hconst t ⟨ht_gt_a, ht_neg⟩]
  have hG_const : EqOn G (fun _ => (V : ℂ)) U :=
    hG_ana.eqOn_of_preconnected_of_frequently_eq (analyticOnNhd_const)
      hU_convex.isPreconnected hz_acc hfreq
  -- Now evaluate at large positive t
  have hreal_eq : ∀ t : ℝ, 0 < t →
      remainder μ t + c * (Real.sqrt (1 + t ^ 2) + t) = V := by
    intro t ht
    have hzU : (t : ℂ) ∈ U := ⟨by simp; linarith, by simp⟩
    have h1 := hG_const hzU
    rw [hG_real t (by linarith)] at h1
    exact Complex.ofReal_injective h1
  by_cases hc0 : c = 0
  · let t : ℝ := ((μ Set.univ).toReal + 1) / V
    have ht : 0 < t := by positivity
    have heq := hreal_eq t ht
    rw [hc0, zero_mul, add_zero] at heq
    have hrem_le : remainder μ t ≤ (μ Set.univ).toReal / t := by
      unfold remainder
      have hbound : ∀ y : Box R, 1 / Real.sqrt (t ^ 2 + 2 * t * y.val.1 + y.val.2) ≤ 1 / t := by
        intro y
        have hy1 : 0 ≤ y.val.1 := y.property.1.1
        have hy2 : 1 ≤ y.val.2 := y.property.1.2
        have hsq : t ^ 2 ≤ t ^ 2 + 2 * t * y.val.1 + y.val.2 := by nlinarith
        have hrt : t ≤ Real.sqrt (t ^ 2 + 2 * t * y.val.1 + y.val.2) := by
          conv_lhs => rw [← Real.sqrt_sq (le_of_lt ht)]
          exact Real.sqrt_le_sqrt hsq
        exact one_div_le_one_div_of_le ht hrt
      have hint : Integrable (fun y : Box R => 1 / Real.sqrt (t ^ 2 + 2 * t * y.val.1 + y.val.2)) μ := by
        have hcont : Continuous (fun y : Box R => 1 / Real.sqrt (t ^ 2 + 2 * t * y.val.1 + y.val.2)) := by
          apply Continuous.div continuous_const
          · exact ((continuous_const.add (continuous_const.mul (continuous_fst.comp continuous_subtype_val))).add
              (continuous_snd.comp continuous_subtype_val)).sqrt
          · intro y
            have hy1 : 0 ≤ y.val.1 := y.property.1.1
            have hy2 : 1 ≤ y.val.2 := y.property.1.2
            exact ne_of_gt (Real.sqrt_pos.mpr (by nlinarith))
        exact Integrable.of_bound hcont.aestronglyMeasurable (1 / t)
          (ae_of_all μ fun y => by
            rw [Real.norm_of_nonneg (by positivity)]
            exact hbound y)
      calc ∫ y, 1 / Real.sqrt (t ^ 2 + 2 * t * y.val.1 + y.val.2) ∂μ
          ≤ ∫ _y : Box R, (1 / t) ∂μ := integral_mono hint (integrable_const _) hbound
        _ = (μ Set.univ).toReal / t := by
            rw [integral_const, smul_eq_mul, Measure.real, mul_one_div]
    have hlt : (μ Set.univ).toReal / t < V := by
      dsimp [t]
      rw [div_div_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith
    linarith
  · have hc_pos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
    let t : ℝ := (V + 1) / c
    have ht : 0 < t := by positivity
    have heq := hreal_eq t ht
    have hrem_nonneg : 0 ≤ remainder μ t :=
      integral_nonneg (fun y => by positivity)
    have hsqrt_nonneg : 0 ≤ Real.sqrt (1 + t ^ 2) := Real.sqrt_nonneg _
    have hct : c * t = V + 1 := mul_div_cancel₀ (V + 1) (ne_of_gt hc_pos)
    nlinarith
