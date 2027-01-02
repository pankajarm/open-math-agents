import OMAStatements.S_mo_461117_c2
import Mathlib
namespace HalfEis
open OMA.S_mo_461117_c2
open Complex MeasureTheory Set Filter Topology Asymptotics
open scoped FourierTransform

lemma hcongr {f g : ℕ → ℂ} {a : ℂ} (h : ∀ n, f n = g n) : HasSum f a ↔ HasSum g a := by
  rw [funext h]

lemma intOn {s b : ℝ} (hs : 0 < s) (hb : 0 < b) :
    IntegrableOn (fun t : ℝ => t ^ (s - 1) * Real.exp (-(b * t))) (Ioi 0) := by
  have := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := s - 1) (b := b) (by linarith) one_pos hb
  simpa using this

lemma normTerm {s t : ℝ} (ht : 0 < t) (z : ℂ) :
    ‖(t : ℂ) ^ ((s : ℂ) - 1) * cexp (-(z * t))‖ = t ^ (s - 1) * Real.exp (-(z.re * t)) := by
  rw [norm_mul, norm_cpow_eq_rpow_re_of_pos ht, norm_exp]
  simp

lemma measTerm (s z : ℂ) : AEStronglyMeasurable (fun t : ℝ => (t : ℂ) ^ (s - 1) * cexp (-(z * t)))
    (volume.restrict (Ioi 0)) := by
  refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
  refine ContinuousOn.mul ?_ (by fun_prop)
  intro t ht
  exact (continuousAt_ofReal_cpow_const t _ (Or.inr (ne_of_gt ht))).continuousWithinAt

lemma intC {s : ℝ} (hs : 0 < s) {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ ((s : ℂ) - 1) * cexp (-(z * t))) (Ioi 0) := by
  refine Integrable.mono' (intOn hs hz) (measTerm _ _) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact (normTerm ht z).le

lemma diffF {s : ℝ} (hs : 0 < s) {z : ℂ} (hz : 0 < z.re) :
    DifferentiableAt ℂ (fun w : ℂ => ∫ t : ℝ in Ioi 0, (t : ℂ) ^ ((s : ℂ) - 1) * cexp (-(w * t))) z := by
  have hb : 0 < z.re / 2 := by linarith
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℂ)
    (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := fun (w : ℂ) (t : ℝ) => (t : ℂ) ^ ((s : ℂ) - 1) * cexp (-(w * t)))
    (F' := fun (w : ℂ) (t : ℝ) => (t : ℂ) ^ ((s : ℂ) - 1) * (cexp (-(w * t)) * (-t)))
    (x₀ := z) (bound := fun t => t ^ ((s + 1) - 1) * Real.exp (-(z.re / 2 * t)))
    (s := Metric.ball z (z.re / 2)) (Metric.ball_mem_nhds _ hb)
    (Eventually.of_forall fun w => measTerm _ _) (intC hs hz) ?_ ?_ (intOn (by linarith) hb) ?_
  · exact key.2.differentiableAt
  · have := (measTerm (s : ℂ) z).mul (Continuous.aestronglyMeasurable (f := fun t : ℝ => (-t : ℂ)) (by fun_prop))
    refine this.congr (Eventually.of_forall fun t => ?_)
    simp only [Pi.mul_apply]; ring
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht w hw
    have ht' : (0 : ℝ) < t := ht
    rw [← mul_assoc, norm_mul, normTerm ht', norm_neg, norm_real, Real.norm_of_nonneg ht'.le,
      mul_right_comm]
    have h1 : t ^ (s - 1) * t = t ^ ((s + 1) - 1) := by
      rw [← Real.rpow_add_one ht'.ne']; ring_nf
    rw [h1]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
    have h2 : |(w - z).re| < z.re / 2 := (abs_re_le_norm _).trans_lt (by simpa [dist_eq_norm] using hw)
    rw [sub_re, abs_lt] at h2
    nlinarith [h2.1]
  · refine Eventually.of_forall fun t w _ => ?_
    have h : HasDerivAt (fun w : ℂ => -(w * (t : ℂ))) (-t) w := by
      have h0 : HasDerivAt (fun w : ℂ => w * (t : ℂ)) t w := by
        simpa using (hasDerivAt_id w).mul_const (t : ℂ)
      exact h0.neg
    exact h.cexp.const_mul _

lemma gammaInt {s : ℝ} (hs : 0 < s) {z : ℂ} (hz : 0 < z.re) :
    ∫ t : ℝ in Ioi 0, (t : ℂ) ^ ((s : ℂ) - 1) * cexp (-(z * t)) = (1 / z) ^ (s : ℂ) * Gamma s := by
  have ho : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const continuous_re
  have hl : DifferentiableOn ℂ (fun w : ℂ => ∫ t : ℝ in Ioi 0, (t : ℂ) ^ ((s : ℂ) - 1) * cexp (-(w * t)))
      {z | 0 < z.re} := fun w hw => (diffF hs hw).differentiableWithinAt
  have hr : DifferentiableOn ℂ (fun w : ℂ => (1 / w) ^ (s : ℂ) * Gamma s) {z | 0 < z.re} := by
    intro w hw
    have hw' : 0 < w.re := hw
    have h0 : w ≠ 0 := by rintro rfl; simp at hw'
    have h1 : (1 / w) ∈ slitPlane := by
      left; rw [one_div, inv_re]; exact div_pos hw' (normSq_pos.2 h0)
    exact ((((differentiableAt_const _).div differentiableAt_id h0).cpow_const h1).mul_const _).differentiableWithinAt
  refine (hl.analyticOnNhd ho).eqOn_of_preconnected_of_frequently_eq (hr.analyticOnNhd ho)
    (convex_halfSpace_re_gt 0).isPreconnected (z₀ := 1) (by simp) ?_ hz
  have ht : Tendsto (fun n : ℕ => ((1 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝[≠] 1) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
    · have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add 1
      rw [add_zero] at this
      exact (continuous_ofReal.tendsto' 1 1 (by simp)).comp this
    · have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      simp only [mem_compl_iff, mem_singleton_iff]
      intro h
      have h' := congrArg re h
      rw [ofReal_re, one_re] at h'
      linarith
  refine ht.frequently (Frequently.of_forall fun n => ?_)
  have hp : (0 : ℝ) < 1 + 1 / ((n : ℝ) + 1) := by positivity
  exact integral_cpow_mul_exp_neg_mul_Ioi (a := (s : ℂ)) (by simpa using hs) hp

/-- the function for Poisson summation -/
noncomputable def g (s : ℝ) (τ : ℂ) (t : ℝ) : ℂ :=
  if 0 < t then (t : ℂ) ^ ((s : ℂ) - 1) * cexp (-((-(2 * Real.pi * I * τ)) * t)) else 0

lemma contg {s : ℝ} (hs : 1 < s) (τ : ℂ) : Continuous (g s τ) := by
  have h : g s τ = fun t : ℝ => ((max t 0 : ℝ) : ℂ) ^ ((s : ℂ) - 1) * cexp (-((-(2 * Real.pi * I * τ)) * t)) := by
    ext t
    unfold g
    split_ifs with h
    · rw [max_eq_left h.le]
    · rw [max_eq_right (not_lt.1 h), ofReal_zero, zero_cpow, zero_mul]
      intro h0
      have := congrArg re h0
      simp at this
      linarith
  rw [h]
  refine Continuous.mul ?_ (by fun_prop)
  have := continuous_ofReal_cpow_const (y := (s : ℂ) - 1) (by simpa using hs)
  exact this.comp (continuous_id.max continuous_const)

lemma reTau (τ : ℂ) : (-(2 * Real.pi * I * τ)).re = 2 * Real.pi * τ.im := by
  simp [mul_re, mul_im]

lemma decayg {s : ℝ} {τ : ℂ} (hτ : 0 < τ.im) (b : ℝ) :
    g s τ =O[cocompact ℝ] fun x : ℝ => |x| ^ (-b) := by
  have hb : 0 < 2 * Real.pi * τ.im := by positivity
  rw [cocompact_eq_atBot_atTop, isBigO_sup]
  constructor
  · refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_le_atBot 0] with t ht
    simp only [g, not_lt.2 ht, if_false, norm_zero]; positivity
  · have h1 := (isLittleO_exp_neg_mul_rpow_atTop hb (-b - (s - 1))).isBigO
    have h2 := (isBigO_refl (fun t : ℝ => t ^ (s - 1)) atTop).mul h1
    refine (IsBigO.of_norm_left ?_ )
    refine (h2.congr' ?_ ?_)
    · filter_upwards [eventually_gt_atTop 0] with t ht
      simp only [g, ht, if_true]
      rw [normTerm ht, reTau]; ring_nf
    · filter_upwards [eventually_gt_atTop 0] with t ht
      rw [abs_of_pos ht, ← Real.rpow_add ht]; ring_nf

lemma cpowI {s : ℝ} {w : ℂ} (hw : 0 < w.im) :
    (1 / (-(2 * Real.pi * I * w))) ^ (s : ℂ) =
      (2 * Real.pi : ℂ) ^ (-(s : ℂ)) * cexp (I * Real.pi / 2 * s) * w ^ (-(s : ℂ)) := by
  have hw0 : w ≠ 0 := by rintro rfl; simp at hw
  have h2 : (0 : ℝ) < 2 * Real.pi := by positivity
  have hre : 0 < (-(2 * Real.pi * I * w)).re := by rw [reTau]; positivity
  have hne : -(2 * Real.pi * I * w) ≠ 0 := by intro h; rw [h] at hre; simp at hre
  have h2c : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast h2.ne'
  have hlog : log (-(2 * Real.pi * I * w)) = Real.log (2 * Real.pi) + (log w - Real.pi / 2 * I) := by
    have e : -(2 * Real.pi * I * w) = ((2 * Real.pi : ℝ) : ℂ) * (-I * w) := by push_cast; ring
    have hIw : -I * w ≠ 0 := by simp [hw0]
    rw [e, log_ofReal_mul h2 hIw]
    congr 1
    have h3 := arg_lt_pi_iff.2 (Or.inr hw.ne')
    have h4 : 0 ≤ arg w := arg_nonneg_iff.2 hw.le
    rw [log_mul (by simp) hw0, log_neg_I]
    · ring
    · rw [arg_neg_I]; constructor <;> linarith [Real.pi_pos]
  rw [one_div, inv_cpow _ _ (by
    intro h
    rw [arg_eq_pi_iff] at h
    linarith [h.1]), cpow_def_of_ne_zero hne, hlog, ← exp_neg, cpow_def_of_ne_zero hw0,
    cpow_def_of_ne_zero h2c, ← exp_add, ← exp_add]
  congr 1
  have : log (2 * Real.pi : ℂ) = (Real.log (2 * Real.pi) : ℝ) := by
    rw [ofReal_log h2.le, ofReal_mul, ofReal_ofNat]
  rw [this]; push_cast; ring

lemma fourierg {s : ℝ} (hs : 1 < s) {τ : ℂ} (hτ : 0 < τ.im) (m : ℝ) :
    𝓕 (g s τ) m = (2 * Real.pi : ℂ) ^ (-(s : ℂ)) * cexp (I * Real.pi / 2 * s) * Gamma s *
      (τ - m) ^ (-(s : ℂ)) := by
  have hw : 0 < (τ - m).im := by simpa using hτ
  have hz : 0 < (-(2 * Real.pi * I * (τ - m))).re := by rw [reTau]; positivity
  have e : 𝓕 (g s τ) m = ∫ t : ℝ in Ioi 0, (t : ℂ) ^ ((s : ℂ) - 1) *
      cexp (-((-(2 * Real.pi * I * (τ - m))) * t)) := by
    rw [Real.fourier_real_eq_integral_exp_smul, ← integral_indicator measurableSet_Ioi]
    congr 1
    ext t
    by_cases ht : 0 < t
    · rw [indicator_of_mem (show t ∈ Ioi (0 : ℝ) from ht)]
      simp only [g, ht, if_true, smul_eq_mul]
      rw [mul_left_comm, ← exp_add]
      congr 2
      push_cast; ring
    · rw [indicator_of_notMem (show t ∉ Ioi (0 : ℝ) from ht)]
      simp [g, ht]
  rw [e, gammaInt (by linarith) hz, cpowI hw]; ring

/-- the constant of the Lipschitz formula -/
noncomputable def C (s : ℂ) : ℂ := (2 * Real.pi : ℂ) ^ s * cexp (-(I * Real.pi / 2 * s)) / Gamma s

lemma dbl {s : ℝ} (hs : 2 < s) {τ : ℂ} (hτ : 0 < τ.im) :
    Summable fun p : ℤ × ℤ => ‖((p.1 : ℂ) * τ + p.2) ^ (-(s : ℂ))‖ := by
  have h1 := (EisensteinSeries.summable_one_div_norm_rpow hs).mul_left
    (EisensteinSeries.r ⟨τ, hτ⟩ ^ (-s))
  have h2 : Summable fun x : Fin 2 → ℤ => ‖(x 0 : ℂ) * τ + x 1‖ ^ (-s) :=
    Summable.of_nonneg_of_le (fun _ => by positivity)
      (fun x => EisensteinSeries.summand_bound ⟨τ, hτ⟩ (by linarith) x) h1
  refine ((finTwoArrowEquiv ℤ).symm.summable_iff.2 h2).congr fun p => ?_
  rw [← ofReal_neg, norm_cpow_real]
  simp [finTwoArrowEquiv]

lemma row {s : ℝ} (hs : 2 < s) {τ : ℂ} (hτ : 0 < τ.im) :
    Summable fun m : ℤ => (τ + m) ^ (-(s : ℂ)) := by
  have h := (dbl hs hτ).comp_injective (i := fun m : ℤ => ((1 : ℤ), m)) (fun a b h => by simpa using h)
  refine (h.congr fun m => ?_).of_norm
  simp

lemma gnat {s : ℝ} (hs : 1 < s) (τ : ℂ) (n : ℕ) :
    g s τ n = (n : ℂ) ^ ((s : ℂ) - 1) * cexp (2 * Real.pi * I * (n * τ)) := by
  unfold g
  rcases Nat.eq_zero_or_pos n with rfl | h
  · have : (s : ℂ) - 1 ≠ 0 := by
      intro h0
      have := congrArg re h0
      simp at this
      linarith
    simp [zero_cpow this]
  · rw [if_pos (by exact_mod_cast h)]
    push_cast; congr 2; ring

lemma sumg {s : ℝ} (τ : ℂ) (hτ : 0 < τ.im) : Summable fun n : ℤ => g s τ n :=
  summable_of_isBigO (Real.summable_abs_int_rpow one_lt_two)
    ((decayg hτ 2).comp_tendsto Int.tendsto_coe_cofinite)

lemma lipschitz {s : ℝ} (hs : 2 < s) {τ : ℂ} (hτ : 0 < τ.im) :
    HasSum (fun n : ℕ => C s * ((n : ℂ) ^ ((s : ℂ) - 1) * cexp (2 * Real.pi * I * (n * τ))))
      (∑' m : ℤ, (τ + m) ^ (-(s : ℂ))) := by
  have hs1 : 1 < s := by linarith
  have hG : Gamma s ≠ 0 := Gamma_ne_zero_of_re_pos (by simp; linarith)
  have h2c : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < 2 * Real.pi).ne'
  set K : ℂ := (2 * Real.pi : ℂ) ^ (-(s : ℂ)) * cexp (I * Real.pi / 2 * s) * Gamma s with hK
  have hCK : C s * K = 1 := by
    rw [hK, C, cpow_neg]
    have := exp_ne_zero (I * Real.pi / 2 * s)
    have h3 : (2 * Real.pi : ℂ) ^ (s : ℂ) ≠ 0 := by simp [cpow_eq_zero_iff, h2c]
    rw [exp_neg]
    field_simp
  have hF : ∀ m : ℤ, 𝓕 (g s τ) m = K * (τ + ((-m : ℤ) : ℂ)) ^ (-(s : ℂ)) := fun m => by
    rw [fourierg hs1 hτ]; push_cast; rw [sub_eq_add_neg]
  have hrow := row hs hτ
  have hrow' : Summable fun m : ℤ => K * (τ + ((-m : ℤ) : ℂ)) ^ (-(s : ℂ)) :=
    (((Equiv.neg ℤ).summable_iff (f := fun m : ℤ => (τ + m) ^ (-(s : ℂ)))).2 hrow).mul_left K
  have hP := Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable (contg hs1 τ) one_lt_two (decayg hτ 2)
    (hrow'.congr fun m => (hF m).symm) 0
  simp only [zero_add, hF] at hP
  have hP' : ∑' n : ℤ, g s τ n = K * ∑' m : ℤ, (τ + m) ^ (-(s : ℂ)) := by
    rw [hP, ← (Equiv.neg ℤ).tsum_eq (fun m : ℤ => (τ + m) ^ (-(s : ℂ))), ← tsum_mul_left]
    refine tsum_congr fun m => ?_
    simp
  have h1 := (sumg (s := s) τ hτ).hasSum
  rw [hP'] at h1
  have h2 := (Nat.cast_injective (R := ℤ)).hasSum_iff (f := fun n : ℤ => g s τ n)
    (a := K * ∑' m : ℤ, (τ + m) ^ (-(s : ℂ))) (by
      intro x hx
      have : ¬ (0 : ℝ) < x := by
        intro h
        have h' : 0 < x := by exact_mod_cast h
        exact hx ⟨x.toNat, by simp [h'.le]⟩
      simp [g, this])
  have h3 := (h2.2 h1).mul_left (C s)
  rw [← mul_assoc, hCK, one_mul] at h3
  refine (hcongr fun n => ?_).mpr h3
  have e := gnat hs1 τ n
  rw [← e]; simp

lemma natMulCpow {c : ℕ} (hc : 0 < c) {w : ℂ} (hw : w ≠ 0) (a : ℂ) :
    ((c : ℂ) * w) ^ a = (c : ℂ) ^ a * w ^ a := by
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  have hc0 : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  rw [cpow_def_of_ne_zero (mul_ne_zero hc0 hw), cpow_def_of_ne_zero hc0, cpow_def_of_ne_zero hw, ← exp_add]
  have := log_ofReal_mul hc' hw
  rw [ofReal_natCast] at this
  rw [this, ← ofReal_natCast, ofReal_log hc'.le]
  ring_nf

/-- finite exponential sum -/
noncomputable def S (χ : ℕ → ℤ → ℂ) (c n : ℕ) : ℂ :=
  ∑ r ∈ Finset.range c, χ c r * cexp (2 * Real.pi * I * (n * r / c))

lemma perRow {s : ℝ} (hs : 2 < s) (χ : ℕ → ℤ → ℂ) (hp : ∀ c d m, χ c (d + c * m) = χ c d)
    {τ : ℂ} (hτ : 0 < τ.im) {c : ℕ} (hc : 0 < c)
    (hsum : Summable fun d : ℤ => χ c d * ((c : ℂ) * τ + d) ^ (-(s : ℂ))) :
    HasSum (fun n : ℕ => C s * (n : ℂ) ^ ((s : ℂ) - 1) * ((c : ℂ) ^ (-(s : ℂ)) * S χ c n) *
        cexp (2 * Real.pi * I * (n * τ)))
      (∑' d : ℤ, χ c d * ((c : ℂ) * τ + d) ^ (-(s : ℂ))) := by
  have : NeZero c := ⟨hc.ne'⟩
  have hc0 : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have him : ∀ r : ℕ, 0 < (τ + (r : ℂ) / c).im := fun r => by
    have : ((r : ℂ) / c).im = 0 := by
      rw [← ofReal_natCast, ← ofReal_natCast, ← ofReal_div, ofReal_im]
    rw [add_im, this, add_zero]; exact hτ
  have hterm : ∀ (r : Fin c) (m : ℤ), χ c ((Int.divModEquiv c).symm (m, r)) *
      ((c : ℂ) * τ + ((Int.divModEquiv c).symm (m, r) : ℤ)) ^ (-(s : ℂ)) =
      χ c (r : ℕ) * (c : ℂ) ^ (-(s : ℂ)) * ((τ + ((r : ℕ) : ℂ) / c) + m) ^ (-(s : ℂ)) := by
    intro r m
    have e : ((Int.divModEquiv c).symm (m, r) : ℤ) = ((r : ℕ) : ℤ) + c * m := by
      simp [Int.divModEquiv]; ring
    rw [e, hp, mul_assoc, ← natMulCpow hc]
    · congr 2
      push_cast; field_simp; ring
    · intro h
      have h1 := him r
      have h2 := congrArg im h
      rw [add_im, intCast_im, zero_im, add_zero] at h2
      linarith
  have hT : ∑' d : ℤ, χ c d * ((c : ℂ) * τ + d) ^ (-(s : ℂ)) =
      ∑ r : Fin c, χ c (r : ℕ) * (c : ℂ) ^ (-(s : ℂ)) *
        ∑' m : ℤ, ((τ + ((r : ℕ) : ℂ) / c) + m) ^ (-(s : ℂ)) := by
    have hs' := ((Int.divModEquiv c).symm.summable_iff
      (f := fun d : ℤ => χ c d * ((c : ℂ) * τ + d) ^ (-(s : ℂ)))).2 hsum
    have hs2 := ((Equiv.prodComm (Fin c) ℤ).summable_iff).2 hs'
    have e2 := hs2.tsum_prod.trans (tsum_fintype _)
    rw [← (Int.divModEquiv c).symm.tsum_eq, ← (Equiv.prodComm (Fin c) ℤ).tsum_eq]
    refine e2.trans ?_
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← tsum_mul_left]
    exact tsum_congr fun m => hterm r m
  rw [hT]
  have h := hasSum_sum (s := (Finset.univ : Finset (Fin c)))
    (fun r _ => (lipschitz hs (him r)).mul_left (χ c (r : ℕ) * (c : ℂ) ^ (-(s : ℂ))))
  refine (hcongr fun n => ?_).mpr h
  have eS : S χ c n = ∑ r : Fin c, χ c (r : ℕ) * cexp (2 * Real.pi * I * (n * (r : ℕ) / c)) := by
    unfold S
    exact Finset.sum_range (fun r : ℕ => χ c r * cexp (2 * Real.pi * I * (n * r / c)))
  rw [eS, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ => ?_
  have : cexp (2 * Real.pi * I * (n * (τ + ((r : ℕ) : ℂ) / c))) =
      cexp (2 * Real.pi * I * (n * τ)) * cexp (2 * Real.pi * I * (n * (r : ℕ) / c)) := by
    rw [← exp_add]; congr 1; ring
  rw [this]; ring

lemma sumF {s : ℝ} (hs : 2 < s) (χ : ℕ → ℤ → ℂ) (hb : ∀ c d, ‖χ c d‖ ≤ 1) {τ : ℂ} (hτ : 0 < τ.im) :
    Summable fun p : ℕ × ℤ => χ p.1 p.2 * ((p.1 : ℂ) * τ + p.2) ^ (-(s : ℂ)) := by
  have h := (dbl hs hτ).comp_injective (i := fun p : ℕ × ℤ => ((p.1 : ℤ), p.2))
    (fun a b h => by simpa [Prod.ext_iff] using h)
  refine Summable.of_norm_bounded h fun p => ?_
  rw [norm_mul]
  simpa using mul_le_of_le_one_left (norm_nonneg _) (hb p.1 p.2)

lemma general {s : ℝ} (hs : 2 < s) (χ : ℕ → ℤ → ℂ) (h0 : ∀ d, χ 0 d = 0) (hb : ∀ c d, ‖χ c d‖ ≤ 1)
    (hp : ∀ c d m, χ c (d + c * m) = χ c d) {τ : ℂ} (hτ : 0 < τ.im) :
    HasSum (fun n : ℕ => C s * (n : ℂ) ^ ((s : ℂ) - 1) * (∑' c : ℕ, (c : ℂ) ^ (-(s : ℂ)) * S χ c n) *
        cexp (2 * Real.pi * I * (n * τ)))
      (∑' p : ℕ × ℤ, χ p.1 p.2 * ((p.1 : ℂ) * τ + p.2) ^ (-(s : ℂ))) := by
  have hF := sumF hs χ hb hτ
  set A : ℕ × ℕ → ℂ := fun p => C s * (p.2 : ℂ) ^ ((s : ℂ) - 1) * ((p.1 : ℂ) ^ (-(s : ℂ)) * S χ p.1 p.2) *
        cexp (2 * Real.pi * I * (p.2 * τ)) with hAdef
  have hrow : ∀ c : ℕ, HasSum (fun n : ℕ => A (c, n)) (∑' d : ℤ, χ c d * ((c : ℂ) * τ + d) ^ (-(s : ℂ))) := by
    intro c
    rcases Nat.eq_zero_or_pos c with rfl | hc
    · simp [hAdef, S, h0, hasSum_zero]
    · exact perRow hs χ hp hτ hc (hF.prod_factor c)
  have hS : ∀ c n, ‖S χ c n‖ ≤ c := by
    intro c n
    refine (norm_sum_le _ _).trans ?_
    have : ∀ r ∈ Finset.range c, ‖χ c r * cexp (2 * Real.pi * I * (n * r / c))‖ ≤ 1 := by
      intro r _
      have e : cexp (2 * Real.pi * I * (n * r / c)) = cexp (((2 * Real.pi * (n * r / c) : ℝ) : ℂ) * I) := by
        congr 1; push_cast; ring
      rw [norm_mul, e, norm_exp_ofReal_mul_I, mul_one]; exact hb _ _
    exact (Finset.sum_le_sum this).trans (by simp)
  have hA : Summable A := by
    have h1 : Summable fun c : ℕ => (c : ℝ) ^ (1 - s) := Real.summable_nat_rpow.2 (by linarith)
    have h2 : Summable fun n : ℕ => ‖C s * g s τ n‖ :=
      (((sumg (s := s) τ hτ).comp_injective Nat.cast_injective).mul_left (C s)).norm.congr
        fun n => by simp
    refine Summable.of_norm_bounded (h1.mul_of_nonneg h2 (fun _ => by positivity) (fun _ => by positivity)) ?_
    rintro ⟨c, n⟩
    have e : A (c, n) = ((c : ℂ) ^ (-(s : ℂ)) * S χ c n) * (C s * g s τ n) := by
      rw [gnat (by linarith)]; simp only [hAdef]; ring
    rw [e, norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rcases Nat.eq_zero_or_pos c with rfl | hc
    · simp [S]; positivity
    · have hc' : (0 : ℝ) < c := by exact_mod_cast hc
      rw [norm_mul, ← ofReal_neg, norm_cpow_real, norm_natCast]
      calc (c : ℝ) ^ (-s) * ‖S χ c n‖ ≤ (c : ℝ) ^ (-s) * c := by gcongr; exact hS c n
        _ = (c : ℝ) ^ (1 - s) := by rw [← Real.rpow_add_one hc'.ne']; ring_nf
  have e1 : ∑' p : ℕ × ℤ, χ p.1 p.2 * ((p.1 : ℂ) * τ + p.2) ^ (-(s : ℂ)) = ∑' p, A p := by
    rw [hF.tsum_prod, hA.tsum_prod]
    exact tsum_congr fun c => (hrow c).tsum_eq.symm
  rw [e1, ← (Equiv.prodComm ℕ ℕ).tsum_eq]
  have hA' := (Equiv.prodComm ℕ ℕ).summable_iff.2 hA
  have h3 := hA'.hasSum.prod_fiberwise (fun n => (hA'.prod_factor n).hasSum)
  have e4 : (fun n : ℕ => C s * (n : ℂ) ^ ((s : ℂ) - 1) * (∑' c : ℕ, (c : ℂ) ^ (-(s : ℂ)) * S χ c n) *
        cexp (2 * Real.pi * I * (n * τ))) = fun n => ∑' m : ℕ, (A ∘ (Equiv.prodComm ℕ ℕ)) (n, m) := ?_
  · rw [e4]; exact h3
  ext n
  simp only [Function.comp_apply, Equiv.prodComm_apply, Prod.swap_prod_mk, hAdef]
  rw [tsum_mul_right, tsum_mul_left]

lemma eps_norm (d n : ℕ) : ‖eps d ^ n‖ = 1 := by
  rw [norm_pow]; unfold eps; split_ifs <;> simp

lemma eps_mod {a b : ℕ} (h : a % 4 = b % 4) : eps a = eps b := by unfold eps; rw [h]

lemma jac_norm (a : ℤ) (b : ℕ) : ‖(jacobiSym a b : ℂ)‖ ≤ 1 := by
  rcases jacobiSym.trichotomy a b with h | h | h <;> simp [h]

lemma jac4 (a : ℕ) {x : ℕ} (hx : Odd x) : jacobiSym ((4 * a : ℕ) : ℤ) x = jacobiSym a x := by
  have h : Int.gcd 2 x = 1 := by
    have : Nat.gcd 2 x = 1 := (Nat.coprime_two_left).2 hx
    simpa [Int.gcd] using this
  have h4 : ((4 * a : ℕ) : ℤ) = 2 ^ 2 * a := by push_cast; ring
  rw [h4, jacobiSym.mul_left, jacobiSym.sq_one' h, one_mul]

lemma jacMod {c x : ℕ} (hc : 4 ∣ c) (hx : Odd x) : jacobiSym c (x % c) = jacobiSym c x := by
  obtain ⟨a, rfl⟩ := hc
  rw [jac4 a hx, jac4 a (hx.mod_even ((by decide : Even 4).mul_right a)), ← jacobiSym.mod_right' a hx]

lemma jacRefl {c e : ℕ} (hc : 4 ∣ c) (he : Odd e) (h : e < c) : jacobiSym c (c - e) = jacobiSym c e := by
  have hN : Odd (c - e) := by
    obtain ⟨a, rfl⟩ := hc; obtain ⟨b, rfl⟩ := he; exact ⟨2 * a - b - 1, by omega⟩
  have h1 : jacobiSym c (c - e) = jacobiSym e (c - e) := by
    refine jacobiSym.mod_left' ?_
    have : (c : ℤ) = e + (c - e : ℕ) := by omega
    rw [this]; simp
  have h2 : jacobiSym c e = jacobiSym (c - e : ℕ) e := by
    refine jacobiSym.mod_left' ?_
    have : (c : ℤ) = (c - e : ℕ) + e := by omega
    rw [this]; simp
  rw [h1, h2]
  rcases Nat.odd_mod_four_iff.1 (Nat.odd_iff.1 he) with h4 | h4
  · exact jacobiSym.quadratic_reciprocity_one_mod_four h4 hN
  · exact jacobiSym.quadratic_reciprocity_one_mod_four' he (by omega)

/-- the residue symbol at infinity -/
noncomputable def chiInf (k c : ℕ) (d : ℤ) : ℂ :=
  if 4 ∣ c ∧ 0 < c ∧ Odd d then
    (jacobiSym c (d % c).toNat : ℂ) * eps (d % c).toNat ^ (2 * k + 1) else 0

noncomputable def chiZero (k c : ℕ) (d : ℤ) : ℂ :=
  if Odd c then (jacobiSym (-d) c : ℂ) * eps c ^ (2 * k + 1) else 0

lemma chiInf_pos {k c d : ℕ} (hc : 4 ∣ c) (h0 : 0 < c) (hd : Odd d) :
    chiInf k c d = (jacobiSym c d : ℂ) * eps d ^ (2 * k + 1) := by
  have h1 : ((d : ℤ) % c).toNat = d % c := by rw [← Int.natCast_mod, Int.toNat_natCast]
  rw [chiInf, if_pos ⟨hc, h0, by exact_mod_cast hd⟩, h1, jacMod hc hd,
    eps_mod (Nat.mod_mod_of_dvd d hc)]

lemma I_odd (k : ℕ) : (I : ℂ) ^ (2 * k + 1) = (-1) ^ k * I := by
  rw [pow_succ, pow_mul, I_sq]

lemma chiInf_neg {k c e : ℕ} (hc : 4 ∣ c) (h0 : 0 < c) (he : Odd e) :
    chiInf k c (-(e : ℤ)) = (jacobiSym (-(c : ℤ)) e : ℂ) * eps e ^ (2 * k + 1) * ((-1) ^ k * I) := by
  have hm : e % c < c := Nat.mod_lt _ h0
  have ho : Odd (e % c) := he.mod_even ((by decide : Even 4).trans_dvd hc)
  have hpos : 0 < e % c := ho.pos
  have h1 : ((-(e : ℤ)) % c).toNat = c - e % c := by
    have : (-(e : ℤ)) % c = ((c - e % c : ℕ) : ℤ) := by
      have h2 : (-(e : ℤ)) = ((c - e % c : ℕ) : ℤ) + c * (-(e / c : ℕ) - 1) := by
        have h3 : (e : ℤ) = c * (e / c : ℕ) + (e % c : ℕ) := by exact_mod_cast (Nat.div_add_mod e c).symm
        rw [Nat.cast_sub hm.le]; linear_combination -h3
      rw [h2, Int.add_mul_emod_self_left]
      exact Int.emod_eq_of_lt (by positivity) (by omega)
    rw [this, Int.toNat_natCast]
  have h4 : e % c % 4 = e % 4 := Nat.mod_mod_of_dvd e hc
  rw [chiInf, if_pos ⟨hc, h0, by simpa using he⟩, h1, jacRefl hc ho hm, jacMod hc he, jacobiSym.neg _ he]
  rcases Nat.odd_mod_four_iff.1 (Nat.odd_iff.1 he) with h5 | h5
  · have h6 : (c - e % c) % 4 = 3 := by omega
    rw [ZMod.χ₄_nat_one_mod_four h5]
    simp [eps, h5, h6, I_odd]
  · have h6 : (c - e % c) % 4 = 1 := by omega
    rw [ZMod.χ₄_nat_three_mod_four h5]
    simp only [eps, h5, h6, if_true, one_pow]
    rw [if_neg (by norm_num), I_odd]
    have h7 : ((-1 : ℂ) ^ k) * (-1) ^ k = 1 := by rw [← mul_pow]; simp
    push_cast
    linear_combination (jacobiSym c e : ℂ) * (I ^ 2 * h7 + I_sq)

lemma wt_gt {k : ℕ} (hk : 2 ≤ k) : (2 : ℝ) < k + 1 / 2 := by
  have : (2 : ℝ) ≤ k := by exact_mod_cast hk
  linarith

lemma exp_wt (k : ℕ) : cexp (I * Real.pi * wt k) = (-1) ^ k * I := by
  have : I * Real.pi * wt k = (k : ℂ) * (Real.pi * I) + Real.pi / 2 * I := by
    unfold wt; push_cast; ring
  rw [this, exp_add, exp_nat_mul, exp_pi_mul_I, exp_pi_div_two_mul_I]

lemma neg_cpow_wt (k : ℕ) {w : ℂ} (hw : 0 < w.im) :
    (-w) ^ (-wt k) = (-1) ^ k * I * w ^ (-wt k) := by
  have h0 : w ≠ 0 := by rintro rfl; simp at hw
  have hl : log (-w) = log w - Real.pi * I := by
    unfold log
    rw [norm_neg, arg_neg_eq_arg_sub_pi_of_im_pos hw]; push_cast; ring
  rw [cpow_def_of_ne_zero (neg_ne_zero.2 h0), cpow_def_of_ne_zero h0, hl, ← exp_wt, ← exp_add]
  congr 1; ring

lemma divide_cpow (k : ℕ) {w τ : ℂ} (hw : 0 < w.im) (hτ : 0 < τ.im) :
    (w / τ) ^ (-wt k) * τ ^ (-wt k) = w ^ (-wt k) := by
  have h0 : w ≠ 0 := by rintro rfl; simp at hw
  have h1 : τ ≠ 0 := by rintro rfl; simp at hτ
  have a1 := arg_lt_pi_iff.2 (Or.inr hw.ne')
  have a2 : 0 ≤ arg w := arg_nonneg_iff.2 hw.le
  have a3 := arg_lt_pi_iff.2 (Or.inr hτ.ne')
  have a4 : 0 ≤ arg τ := arg_nonneg_iff.2 hτ.le
  have a5 : arg τ⁻¹ = - arg τ := by rw [arg_inv, if_neg a3.ne]
  have hl : log (w / τ) = log w - log τ := by
    rw [div_eq_mul_inv, log_mul h0 (inv_ne_zero h1), log_inv _ a3.ne]
    · ring
    · rw [a5]; constructor <;> linarith
  rw [cpow_def_of_ne_zero (div_ne_zero h0 h1), cpow_def_of_ne_zero h0, cpow_def_of_ne_zero h1, hl, ← exp_add]
  congr 1; ring

lemma expPow (τ : ℂ) (n : ℕ) : cexp (2 * Real.pi * I * (n * τ)) = cexp (2 * Real.pi * I * τ) ^ n := by
  rw [← exp_nat_mul]; congr 1; ring

lemma shift {f : ℕ → ℂ} {a : ℂ} (h : HasSum f a) (h0 : f 0 = 0) : HasSum (fun n => f (n + 1)) a := by
  rw [hasSum_nat_add_iff' 1 |>.symm.trans Iff.rfl.symm] at h
  simpa [h0] using h

lemma zero_wt {k : ℕ} (hk : 2 ≤ k) : ((0 : ℕ) : ℂ) ^ (wt k - 1) = 0 := by
  rw [Nat.cast_zero, zero_cpow]
  intro h
  have := congrArg re h
  have h2 := wt_gt hk
  simp [wt] at this
  linarith

lemma genInf {k : ℕ} (hk : 2 ≤ k) {τ : ℂ} (hτ : 0 < τ.im) :
    HasSum (fun n : ℕ => coeffInf k (n + 1) * cexp (2 * Real.pi * I * τ) ^ (n + 1))
      (∑' p : ℕ × ℤ, chiInf k p.1 p.2 * ((p.1 : ℂ) * τ + p.2) ^ (-wt k)) := by
  have h := general (wt_gt hk) (chiInf k) (by intro d; simp [chiInf]) ?_ ?_ hτ
  · have e : ∀ n : ℕ, C (wt k) * (n : ℂ) ^ (wt k - 1) * (∑' c : ℕ, (c : ℂ) ^ (-wt k) * S (chiInf k) c n) *
        cexp (2 * Real.pi * I * (n * τ)) = coeffInf k n * cexp (2 * Real.pi * I * τ) ^ n := by
      intro n
      rw [expPow]
      unfold coeffInf C pref
      congr 3
      ext c
      split_ifs with hc
      · congr 1
        refine Finset.sum_congr rfl fun r hr => ?_
        split_ifs with h1
        · rw [chiInf_pos hc.1 hc.2 h1]
        · rw [chiInf, if_neg (by rintro ⟨_, _, h2⟩; exact h1 (by exact_mod_cast h2)), zero_mul]
      · have : S (chiInf k) c n = 0 := Finset.sum_eq_zero fun r _ => by
          rw [chiInf, if_neg (by rintro ⟨h1, h2, _⟩; exact hc ⟨h1, h2⟩), zero_mul]
        rw [this, mul_zero]
    have h' : HasSum (fun n : ℕ => coeffInf k n * cexp (2 * Real.pi * I * τ) ^ n)
      (∑' p : ℕ × ℤ, chiInf k p.1 p.2 * ((p.1 : ℂ) * τ + p.2) ^ (-wt k)) := by
      rw [← funext e]; exact h
    exact shift h' (by rw [coeffInf, zero_wt hk]; simp)
  · intro c d
    unfold chiInf
    split_ifs
    · rw [norm_mul, eps_norm, mul_one]; exact jac_norm _ _
    · simp
  · intro c d m
    unfold chiInf
    by_cases hc : 4 ∣ c
    · have : Odd (d + c * m) ↔ Odd d := by
        obtain ⟨a, rfl⟩ := hc
        rw [Int.odd_add]
        have : Even (4 * (a : ℤ) * m) := ⟨2 * a * m, by ring⟩
        rw [Nat.cast_mul, Nat.cast_ofNat]
        exact iff_true_right this
      simp only [this, Int.add_mul_emod_self_left]
    · simp [hc]

lemma genZero {k : ℕ} (hk : 2 ≤ k) {τ : ℂ} (hτ : 0 < τ.im) :
    HasSum (fun n : ℕ => pref k * shimuraCoeff k (n + 1) * cexp (2 * Real.pi * I * τ) ^ (n + 1))
      (∑' p : ℕ × ℤ, chiZero k p.1 p.2 * ((p.1 : ℂ) * τ + p.2) ^ (-wt k)) := by
  have h := general (wt_gt hk) (chiZero k) (by intro d; simp [chiZero]) ?_ ?_ hτ
  · have e : ∀ n : ℕ, C (wt k) * (n : ℂ) ^ (wt k - 1) * (∑' c : ℕ, (c : ℂ) ^ (-wt k) * S (chiZero k) c n) *
        cexp (2 * Real.pi * I * (n * τ)) = pref k * shimuraCoeff k n * cexp (2 * Real.pi * I * τ) ^ n := by
      intro n
      rw [expPow]
      unfold shimuraCoeff C pref
      rw [← mul_assoc]
      congr 3
      ext c
      split_ifs with hc
      · have e5 : S (chiZero k) c n = eps c ^ (2 * k + 1) * ∑ r ∈ Finset.range c,
            (jacobiSym (-(r : ℤ)) c : ℂ) * cexp (2 * Real.pi * I * (n * r / c)) := by
          rw [S, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r hr => ?_
          rw [chiZero, if_pos hc]; ring
        rw [e5]; ring
      · have : S (chiZero k) c n = 0 := Finset.sum_eq_zero fun r _ => by
          rw [chiZero, if_neg hc, zero_mul]
        rw [this, mul_zero]
    have h' : HasSum (fun n : ℕ => pref k * shimuraCoeff k n * cexp (2 * Real.pi * I * τ) ^ n)
      (∑' p : ℕ × ℤ, chiZero k p.1 p.2 * ((p.1 : ℂ) * τ + p.2) ^ (-wt k)) := by
      rw [← funext e]; exact h
    exact shift h' (by rw [shimuraCoeff, zero_wt hk]; simp)
  · intro c d
    unfold chiZero
    split_ifs
    · rw [norm_mul, eps_norm, mul_one]; exact jac_norm _ _
    · simp
  · intro c d m
    unfold chiZero
    have : jacobiSym (-(d + c * m)) c = jacobiSym (-d) c := by
      refine jacobiSym.mod_left' ?_
      rw [show -(d + c * m) = -d + c * (-m) by ring, Int.add_mul_emod_self_left]
    rw [this]

/-- the index map folding the two signs of c -/
def fold (p : {p : ℕ × ℤ // 0 < p.1 ∧ p.2 ≠ 0}) : ℤ × ℕ :=
  if 0 < p.1.2 then ((p.1.1 : ℤ), p.1.2.toNat) else (-(p.1.1 : ℤ), (-p.1.2).toNat)

lemma fold_inj : Function.Injective fold := by
  rintro ⟨⟨a, b⟩, ha, hb⟩ ⟨⟨c, d⟩, hc, hd⟩ h
  simp only at ha hb hc hd
  simp only [fold] at h
  simp only [Subtype.mk.injEq, Prod.mk.injEq]
  split_ifs at h <;> simp only [Prod.mk.injEq] at h <;> omega

lemma fold_term (k : ℕ) {τ : ℂ} (hτ : 0 < τ.im) (p : {p : ℕ × ℤ // 0 < p.1 ∧ p.2 ≠ 0}) :
    termInf k τ (fold p) = chiInf k p.1.1 p.1.2 * ((p.1.1 : ℂ) * τ + p.1.2) ^ (-wt k) := by
  obtain ⟨⟨c, d⟩, hc, hd⟩ := p
  simp only at hc hd
  simp only [fold]
  rcases lt_or_gt_of_ne hd with h | h
  · obtain ⟨e, rfl⟩ : ∃ e : ℕ, d = -(e : ℤ) := ⟨(-d).toNat, by omega⟩
    rw [if_neg (by omega)]
    simp only [neg_neg, Int.toNat_natCast, termInf]
    by_cases h4 : 4 ∣ c ∧ Odd e
    · rw [if_pos ⟨by rw [dvd_neg]; exact_mod_cast h4.1, h4.2⟩, chiInf_neg h4.1 hc h4.2]
      have hw : 0 < ((c : ℂ) * τ + ((-(e : ℤ) : ℤ) : ℂ)).im := by
        have : (0 : ℝ) < c := by exact_mod_cast hc
        rw [add_im, intCast_im, add_zero, ← ofReal_natCast, im_ofReal_mul]; positivity
      have e1 : (((-(c : ℤ) : ℤ) : ℂ) * τ + (e : ℂ)) = -((c : ℂ) * τ + ((-(e : ℤ) : ℤ) : ℂ)) := by
        push_cast; ring
      rw [e1, neg_cpow_wt k hw]; ring
    · rw [if_neg (by rintro ⟨h1, h2⟩; rw [dvd_neg] at h1; exact h4 ⟨by exact_mod_cast h1, h2⟩), chiInf,
        if_neg (by rintro ⟨h1, _, h2⟩; exact h4 ⟨h1, by simpa using h2⟩), zero_mul]
  · obtain ⟨e, rfl⟩ : ∃ e : ℕ, d = (e : ℤ) := ⟨d.toNat, by omega⟩
    rw [if_pos h]
    simp only [Int.toNat_natCast, termInf]
    by_cases h4 : 4 ∣ c ∧ Odd e
    · rw [if_pos ⟨by exact_mod_cast h4.1, h4.2⟩, chiInf_pos h4.1 hc h4.2]; simp
    · rw [if_neg (by rintro ⟨h1, h2⟩; exact h4 ⟨by exact_mod_cast h1, h2⟩), chiInf,
        if_neg (by rintro ⟨h1, _, h2⟩; exact h4 ⟨h1, by exact_mod_cast h2⟩), zero_mul]

lemma sumChiInf {k : ℕ} (hk : 2 ≤ k) {τ : ℂ} (hτ : 0 < τ.im) :
    Summable fun p : ℕ × ℤ => chiInf k p.1 p.2 * ((p.1 : ℂ) * τ + p.2) ^ (-wt k) := by
  refine sumF (wt_gt hk) (chiInf k) ?_ hτ
  intro c d
  unfold chiInf
  split_ifs
  · rw [norm_mul, eps_norm, mul_one]; exact jac_norm _ _
  · simp

lemma infSum {k : ℕ} (hk : 2 ≤ k) {τ : ℂ} (hτ : 0 < τ.im) :
    HasSum (termInf k τ)
      (1 + ∑' p : ℕ × ℤ, chiInf k p.1 p.2 * ((p.1 : ℂ) * τ + p.2) ^ (-wt k)) := by
  set T := ∑' p : ℕ × ℤ, chiInf k p.1 p.2 * ((p.1 : ℂ) * τ + p.2) ^ (-wt k) with hT
  have h1 := (sumChiInf hk hτ).hasSum
  rw [← hT] at h1
  have h2 := ((Subtype.val_injective (p := fun p : ℕ × ℤ => 0 < p.1 ∧ p.2 ≠ 0)).hasSum_iff (by
    intro x hx
    have : ¬ (0 < x.1 ∧ x.2 ≠ 0) := by simpa using hx
    rw [chiInf, if_neg, zero_mul]
    rintro ⟨_, h3, h4⟩
    exact this ⟨h3, by rintro h5; rw [h5] at h4; simp at h4⟩)).2 h1
  let f' : ℤ × ℕ → ℂ := fun p => if p.1 = 0 then 0 else termInf k τ p
  have h3 : HasSum (f' ∘ fold) T := by
    convert h2 using 1
    ext p
    have hne : (fold p).1 ≠ 0 := by
      have := p.2.1
      unfold fold; split_ifs <;> simp <;> omega
    simp only [Function.comp_apply, f', if_neg hne]
    exact fold_term k hτ p
  have h4 := (fold_inj.hasSum_iff (f := f') (by
    rintro ⟨c, d⟩ hx
    simp only [f']
    split_ifs with h0
    · rfl
    · rw [termInf, if_neg]
      rintro ⟨_, h6⟩
      have h6' : 0 < d := h6.pos
      apply hx
      rcases lt_or_gt_of_ne h0 with h | h
      · refine ⟨⟨(c.natAbs, -(d : ℤ)), by simp; omega, by simp; omega⟩, ?_⟩
        simp only [fold]; rw [if_neg (by omega), Prod.mk.injEq]
        constructor <;> omega
      · refine ⟨⟨(c.natAbs, (d : ℤ)), by simp; omega, by simp; omega⟩, ?_⟩
        simp only [fold]; rw [if_pos (by omega), Prod.mk.injEq]
        constructor <;> omega)).1 h3
  have h5 := (hasSum_ite_eq ((0 : ℤ), 1) (1 : ℂ)).add h4
  convert h5 using 1
  ext ⟨c, d⟩
  simp only [f']
  by_cases h0 : c = 0
  · subst h0
    by_cases h1 : d = 1
    · subst h1; simp [termInf, eps]
    · simp only [Prod.mk.injEq, true_and, if_neg h1, if_true, add_zero, termInf]
      split_ifs
      · rw [jacobiSym.zero_left]
        · simp
        · rename_i h; have := h.2.pos; omega
      · rfl
  · simp [h0]

lemma zeroSum {k : ℕ} {τ : ℂ} (hτ : 0 < τ.im) :
    EZero k τ = (-1) ^ k * I * ∑' p : ℕ × ℤ, chiZero k p.1 p.2 * ((p.1 : ℂ) * τ + p.2) ^ (-wt k) := by
  have hz : ((-1 : ℂ)) ^ (-(k : ℤ)) = (-1) ^ k := by
    rw [zpow_neg, zpow_natCast, ← inv_pow]; norm_num
  have h1 : τ ≠ 0 := by rintro rfl; simp at hτ
  unfold EZero EInf
  rw [hz, mul_assoc]
  congr 1
  rw [← tsum_mul_left]
  have hi : Function.Injective (fun p : ℕ × ℤ => ((-4 * p.2, p.1) : ℤ × ℕ)) := by
    rintro ⟨a, b⟩ ⟨c, d⟩ h
    simp only [Prod.mk.injEq] at h ⊢; omega
  rw [← hi.tsum_eq]
  · refine tsum_congr ?_
    rintro ⟨m, d⟩
    simp only [termInf, chiZero]
    by_cases hm : Odd m
    · rw [if_pos ⟨⟨-d, by ring⟩, hm⟩, if_pos hm]
      have hj : jacobiSym (-4 * d) m = jacobiSym (-d) m := by
        have h : Int.gcd 2 m = 1 := by
          have : Nat.gcd 2 m = 1 := (Nat.coprime_two_left).2 hm
          simpa [Int.gcd] using this
        rw [show -4 * d = 2 ^ 2 * (-d) by ring, jacobiSym.mul_left, jacobiSym.sq_one' h, one_mul]
      have hw : 0 < ((m : ℂ) * τ + d).im := by
        have : (0 : ℝ) < m := by exact_mod_cast hm.pos
        rw [add_im, intCast_im, add_zero, ← ofReal_natCast, im_ofReal_mul]; positivity
      have e : (((-4 * d : ℤ) : ℂ) * (-1 / (4 * τ)) + m) = ((m : ℂ) * τ + d) / τ := by
        push_cast; field_simp; ring
      rw [hj, e, ← divide_cpow k hw hτ]; ring
    · rw [if_neg (by rintro ⟨_, h⟩; exact hm h), if_neg hm]; simp
  · rintro ⟨c, m⟩ hx
    simp only [Function.mem_support, termInf] at hx
    split_ifs at hx with h
    · obtain ⟨a, ha⟩ := h.1
      exact ⟨(m, -a), by simp only [Prod.mk.injEq, and_true] at ha ⊢; omega⟩
    · simp at hx

lemma final : ∀ k : ℕ, 2 ≤ k → ∀ τ : ℂ, 0 < τ.im →
    Summable (termInf k τ) ∧
    HasSum (fun n : ℕ => coeffInf k (n + 1) * cexp (2 * Real.pi * I * τ) ^ (n + 1)) (EInf k τ - 1) ∧
    HasSum (fun n : ℕ => (-1) ^ k * I * pref k * shimuraCoeff k (n + 1) *
      cexp (2 * Real.pi * I * τ) ^ (n + 1)) (EZero k τ) := by
  intro k hk τ hτ
  have h := infSum hk hτ
  refine ⟨h.summable, ?_, ?_⟩
  · have e : EInf k τ - 1 = ∑' p : ℕ × ℤ, chiInf k p.1 p.2 * ((p.1 : ℂ) * τ + p.2) ^ (-wt k) := by
      unfold EInf; rw [h.tsum_eq]; ring
    rw [e]; exact genInf hk hτ
  · rw [zeroSum hτ]
    have := (genZero hk hτ).mul_left ((-1) ^ k * I)
    refine (hcongr fun n => ?_).mpr this
    ring

end HalfEis

theorem OMA.solution : type_of% @OMA.S_mo_461117_c2.main := HalfEis.final
