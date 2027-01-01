import OMAStatements.S_mo_396536_c2
import Mathlib

namespace W30H
open OMA.S_mo_396536_c2 MeasureTheory ProbabilityTheory Filter Topology Set

/-- The Gaussian density. -/
noncomputable def g (x : ℝ) : ℝ := gaussianPDFReal 0 1 x

lemma g_nonneg (x : ℝ) : 0 ≤ g x := gaussianPDFReal_nonneg 0 1 x

lemma g_deriv (x : ℝ) : HasDerivAt g (-(x * g x)) x := by
  have h1 : HasDerivAt (fun y : ℝ => -(y - 0) ^ 2 / (2 * ((1 : NNReal) : ℝ))) (-x) x := by
    have := (((hasDerivAt_id x).sub_const 0).pow 2).neg.div_const (2 * ((1 : NNReal) : ℝ))
    refine this.congr_deriv ?_
    simp
    ring
  have h2 := (h1.exp).const_mul (√(2 * Real.pi * ((1 : NNReal) : ℝ)))⁻¹
  refine HasDerivAt.congr_deriv (f := g) h2 ?_
  unfold g gaussianPDFReal
  ring

lemma g_cont : Continuous g := continuous_iff_continuousAt.2 fun x => (g_deriv x).continuousAt

lemma g_even (x : ℝ) : g (-x) = g x := by unfold g gaussianPDFReal; simp

lemma int_g (f : ℝ → ℝ) : ∫ x, f x ∂γ = ∫ x, f x * g x := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  exact integral_congr_ae (ae_of_all _ fun x => by simp [g, mul_comm])

lemma integrable_g (f : ℝ → ℝ) : Integrable f γ ↔ Integrable (fun x => f x * g x) := by
  rw [show γ = volume.withDensity (gaussianPDF 0 1) from gaussianReal_of_var_ne_zero 0 one_ne_zero,
    integrable_withDensity_iff (measurable_gaussianPDF 0 1) (ae_of_all _ fun _ => gaussianPDF_lt_top)]
  simp [g, toReal_gaussianPDF]

/-- The pointwise inequality behind the upper bound. -/
lemma pw {p x a b : ℝ} (hp : 2 ≤ p) (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (p - 1) * x ^ (p - 2) * a ^ p + x ^ (p - 1) * (p * a ^ (p - 1) * b) - x ^ p * a ^ p ≤
      -(1 / 4) * (x ^ p * a ^ p) + (4 * p) ^ p * (a ^ p + b ^ p) := by
  have hp0 : 0 < p := by linarith
  have hap : 0 ≤ a ^ p := by positivity
  have h1 : (p - 1) * x ^ (p - 2) ≤ 1 / 2 * x ^ p + (4 * p) ^ p := by
    have e : x ^ p = x ^ (p - 2) * x ^ 2 := by
      rcases hx.eq_or_lt with rfl | h
      · rw [Real.zero_rpow hp0.ne']; simp
      · rw [← Real.rpow_natCast, ← Real.rpow_add h]; congr 1; norm_num
    have hq : 0 ≤ x ^ (p - 2) := by positivity
    have hM : 0 ≤ (4 * p) ^ p := by positivity
    rcases le_total (2 * (p - 1)) (x ^ 2) with h | h
    · rw [e]
      have := mul_le_mul_of_nonneg_left h hq
      linarith
    · have hx2 : x ≤ 4 * p := by
        by_contra hlt
        push Not at hlt
        nlinarith
      have h2 : x ^ (p - 2) ≤ (4 * p) ^ (p - 2) := Real.rpow_le_rpow hx hx2 (by linarith)
      have h3 : (4 * p) ^ p = (4 * p) ^ (p - 2) * (4 * p) ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_add (by positivity)]; congr 1; norm_num
      have h4 : 0 ≤ x ^ p := by positivity
      have h5 : (p - 1) * x ^ (p - 2) ≤ (4 * p) ^ 2 * (4 * p) ^ (p - 2) :=
        mul_le_mul (by nlinarith) h2 hq (by positivity)
      rw [h3]; linarith
  have h2 : x ^ (p - 1) * (p * a ^ (p - 1) * b) ≤ 1 / 4 * (x ^ p * a ^ p) + (4 * p) ^ p * b ^ p := by
    rw [← Real.mul_rpow hx ha, ← Real.mul_rpow (by positivity) hb]
    have e : x ^ (p - 1) * (p * a ^ (p - 1) * b) = (x * a) ^ (p - 1) * (p * b) := by
      rw [Real.mul_rpow hx ha]; ring
    rw [e]
    have hy : 0 ≤ x * a := by positivity
    have hs : ∀ y : ℝ, 0 ≤ y → y ^ p = y ^ (p - 1) * y := fun y hy => by
      rw [← Real.rpow_add_one' hy (by linarith)]; congr 1; ring
    rcases le_total (4 * p * b) (x * a) with h | h
    · have h3 : (x * a) ^ (p - 1) * (p * b) ≤ (x * a) ^ (p - 1) * (1 / 4 * (x * a)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have h4 : 0 ≤ (4 * p * b) ^ p := by positivity
      rw [hs (x * a) hy]; linarith
    · have h3 : (x * a) ^ (p - 1) * (p * b) ≤ (4 * p * b) ^ (p - 1) * (4 * p * b) :=
        mul_le_mul (Real.rpow_le_rpow hy h (by linarith)) (by nlinarith [mul_nonneg hp0.le hb]) (by positivity) (by positivity)
      have h4 : 0 ≤ (x * a) ^ p := by positivity
      rw [hs (4 * p * b) (by positivity)]; linarith
  have h3 := mul_le_mul_of_nonneg_right h1 hap
  nlinarith

/-- The Gaussian Hardy inequality on `[0, R]`, by parts; the boundary term has the good sign. -/
lemma half {p : ℝ} (hp : 2 ≤ p) {v : ℝ → ℝ} (hv : ContDiff ℝ 1 v) {R : ℝ} (hR : 0 ≤ R) :
    ∫ x in (0 : ℝ)..R, |x| ^ p * |v x| ^ p * g x ≤
      4 * (4 * p) ^ p * ∫ x in (0 : ℝ)..R, (|v x| ^ p + |deriv v x| ^ p) * g x := by
  have hp0 : 0 < p := by linarith
  have cv := hv.continuous
  have cv' : Continuous (deriv v) := hv.continuous_deriv le_rfl
  have cg := g_cont
  have cabs : ∀ {f : ℝ → ℝ} {q : ℝ}, 0 ≤ q → Continuous f → Continuous fun x => |f x| ^ q := fun hq hf =>
    hf.abs.rpow_const fun _ => Or.inr hq
  let F : ℝ → ℝ := fun x => x ^ (p - 1) * |v x| ^ p * g x
  let F' : ℝ → ℝ := fun x => ((p - 1) * x ^ (p - 2) * |v x| ^ p +
    x ^ (p - 1) * (p * |v x| ^ (p - 2) * v x * deriv v x)) * g x + x ^ (p - 1) * |v x| ^ p * (-(x * g x))
  have hF : ∀ x, HasDerivAt F (F' x) x := by
    intro x
    have d1 : HasDerivAt (fun y : ℝ => y ^ (p - 1)) ((p - 1) * x ^ (p - 2)) x := by
      have := Real.hasDerivAt_rpow_const (x := x) (p := p - 1) (Or.inr (by linarith))
      rwa [show p - 1 - 1 = p - 2 by ring] at this
    have d2 : HasDerivAt (fun y : ℝ => |v y| ^ p) (p * |v x| ^ (p - 2) * v x * deriv v x) x :=
      (hasDerivAt_abs_rpow (v x) (by linarith)).comp x
        ((hv.differentiable one_ne_zero).differentiableAt.hasDerivAt)
    exact (d1.mul d2).mul (g_deriv x)
  have crp : ∀ {q : ℝ}, 0 ≤ q → Continuous fun x : ℝ => x ^ q := fun hq => Real.continuous_rpow_const hq
  have cF' : Continuous F' := by
    have a1 := crp (show 0 ≤ p - 2 by linarith)
    have a2 := crp (show 0 ≤ p - 1 by linarith)
    have a3 := cabs hp0.le cv
    have a4 := cabs (show 0 ≤ p - 2 by linarith) cv
    exact ((((continuous_const.mul a1).mul a3).add (a2.mul (((continuous_const.mul a4).mul cv).mul cv'))).mul cg).add
      ((a2.mul a3).mul (continuous_id.mul cg).neg)
  have c1 : Continuous fun x => |x| ^ p * |v x| ^ p * g x := ((cabs hp0.le continuous_id).mul (cabs hp0.le cv)).mul cg
  have c2 : Continuous fun x => (|v x| ^ p + |deriv v x| ^ p) * g x := ((cabs hp0.le cv).add (cabs hp0.le cv')).mul cg
  have h1 : 0 ≤ ∫ x in (0 : ℝ)..R, F' x := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hF x) (cF'.intervalIntegrable _ _)]
    have : F 0 = 0 := by simp only [F]; rw [Real.zero_rpow (by linarith)]; simp
    rw [this, sub_zero]
    exact mul_nonneg (by positivity) (g_nonneg R)
  have h2 : ∫ x in (0 : ℝ)..R, F' x ≤ ∫ x in (0 : ℝ)..R,
      (-(1 / 4) * (|x| ^ p * |v x| ^ p * g x) + (4 * p) ^ p * ((|v x| ^ p + |deriv v x| ^ p) * g x)) := by
    refine intervalIntegral.integral_mono_on hR (cF'.intervalIntegrable _ _)
      (((continuous_const.mul c1).add (continuous_const.mul c2)).intervalIntegrable _ _) fun x hx => ?_
    have hx0 : 0 ≤ x := hx.1
    have b1 := pw hp hx0 (abs_nonneg (v x)) (abs_nonneg (deriv v x))
    have b2 : x ^ (p - 1) * (p * |v x| ^ (p - 2) * v x * deriv v x) ≤
        x ^ (p - 1) * (p * |v x| ^ (p - 1) * |deriv v x|) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have e : |v x| ^ (p - 1) = |v x| ^ (p - 2) * |v x| := by
        rw [← Real.rpow_add_one' (abs_nonneg _) (by linarith)]; congr 1; ring
      have b3 : v x * deriv v x ≤ |v x| * |deriv v x| := by rw [← abs_mul]; exact le_abs_self _
      have b4 := mul_le_mul_of_nonneg_left b3 (show 0 ≤ p * |v x| ^ (p - 2) by positivity)
      rw [e]; linarith
    have e2 : x ^ (p - 1) * x = x ^ p := by
      rw [← Real.rpow_add_one' hx0 (by linarith)]; congr 1; ring
    have b5 : ((p - 1) * x ^ (p - 2) * |v x| ^ p + x ^ (p - 1) * (p * |v x| ^ (p - 2) * v x * deriv v x)) -
        x ^ p * |v x| ^ p ≤ -(1 / 4) * (x ^ p * |v x| ^ p) + (4 * p) ^ p * (|v x| ^ p + |deriv v x| ^ p) := by
      linarith
    have b6 := mul_le_mul_of_nonneg_right b5 (g_nonneg x)
    rw [abs_of_nonneg hx0]
    have e3 : F' x = (((p - 1) * x ^ (p - 2) * |v x| ^ p + x ^ (p - 1) * (p * |v x| ^ (p - 2) * v x * deriv v x)) -
        x ^ p * |v x| ^ p) * g x := by
      simp only [F']; rw [← e2]; ring
    rw [e3]
    refine b6.trans_eq ?_
    ring
  have n1 : IntervalIntegrable (fun x => -(1 / 4) * (|x| ^ p * |v x| ^ p * g x)) volume 0 R :=
    (continuous_const.mul c1).intervalIntegrable _ _
  have n2 : IntervalIntegrable (fun x => (4 * p) ^ p * ((|v x| ^ p + |deriv v x| ^ p) * g x)) volume 0 R :=
    (continuous_const.mul c2).intervalIntegrable _ _
  rw [intervalIntegral.integral_add n1 n2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at h2
  linarith

/-- The Gaussian Hardy inequality on the line. -/
lemma hardy {p : ℝ} (hp : 2 ≤ p) {u : ℝ → ℝ} (hu : ContDiff ℝ 1 u)
    (hi : Integrable fun x => (|u x| ^ p + |deriv u x| ^ p) * g x) :
    Integrable (fun x => |x| ^ p * |u x| ^ p * g x) ∧
      ∫ x, |x| ^ p * |u x| ^ p * g x ≤ 4 * (4 * p) ^ p * ∫ x, (|u x| ^ p + |deriv u x| ^ p) * g x := by
  have hp0 : 0 < p := by linarith
  have cu := hu.continuous
  have cu' : Continuous (deriv u) := hu.continuous_deriv le_rfl
  have cg := g_cont
  have cabs : ∀ {f : ℝ → ℝ}, Continuous f → Continuous fun x => |f x| ^ p := fun hf =>
    hf.abs.rpow_const fun _ => Or.inr hp0.le
  let A : ℝ → ℝ := fun x => |x| ^ p * |u x| ^ p * g x
  let B : ℝ → ℝ := fun x => (|u x| ^ p + |deriv u x| ^ p) * g x
  have cA : Continuous A := ((cabs continuous_id).mul (cabs cu)).mul cg
  have cB : Continuous B := ((cabs cu).add (cabs cu')).mul cg
  have A0 : ∀ x, 0 ≤ A x := fun x => mul_nonneg (by positivity) (g_nonneg x)
  have B0 : ∀ x, 0 ≤ B x := fun x => mul_nonneg (by positivity) (g_nonneg x)
  have hM : 0 ≤ 4 * (4 * p) ^ p := by positivity
  have key : ∀ R : ℝ, 0 ≤ R → ∫ x in (-R)..R, A x ≤ 4 * (4 * p) ^ p * ∫ x, B x := by
    intro R hR
    have h1 := half hp hu hR
    have h2 := half hp (v := fun x => u (-x)) (hu.comp contDiff_neg) hR
    have e1 : ∫ x in (0 : ℝ)..R, |x| ^ p * |u (-x)| ^ p * g x = ∫ x in (-R)..0, A x := by
      have := intervalIntegral.integral_comp_neg (a := 0) (b := R) A
      rw [neg_zero] at this
      rw [← this]
      refine intervalIntegral.integral_congr fun x _ => ?_
      simp only [A, abs_neg, g_even]
    have e2 : ∫ x in (0 : ℝ)..R, (|u (-x)| ^ p + |deriv (fun x => u (-x)) x| ^ p) * g x = ∫ x in (-R)..0, B x := by
      have := intervalIntegral.integral_comp_neg (a := 0) (b := R) B
      rw [neg_zero] at this
      rw [← this]
      refine intervalIntegral.integral_congr fun x _ => ?_
      simp only [B, deriv_comp_neg, abs_neg, g_even]
    rw [e1, e2] at h2
    have a1 := intervalIntegral.integral_add_adjacent_intervals (cA.intervalIntegrable (μ := volume) (-R) 0)
      (cA.intervalIntegrable 0 R)
    have a2 := intervalIntegral.integral_add_adjacent_intervals (cB.intervalIntegrable (μ := volume) (-R) 0)
      (cB.intervalIntegrable 0 R)
    have a3 : ∫ x in (-R)..R, B x ≤ ∫ x, B x := by
      rw [intervalIntegral.integral_of_le (by linarith)]
      exact setIntegral_le_integral hi (ae_of_all _ B0)
    have a4 := mul_le_mul_of_nonneg_left a3 hM
    rw [← a1]
    rw [← a2, mul_add] at a4
    change (∫ x in (0 : ℝ)..R, A x) ≤ 4 * (4 * p) ^ p * ∫ x in (0 : ℝ)..R, B x at h1
    linarith
  have hneg : Tendsto (fun R : ℝ => -R) atTop atBot := tendsto_neg_atTop_atBot
  have hA : Integrable A := by
    refine integrable_of_intervalIntegral_norm_bounded (4 * (4 * p) ^ p * ∫ x, B x)
      (fun R => (cA.integrableOn_Icc).mono_set Ioc_subset_Icc_self) hneg tendsto_id ?_
    filter_upwards [eventually_ge_atTop 0] with R hR
    refine le_trans (le_of_eq ?_) (key R hR)
    exact intervalIntegral.integral_congr fun x _ => by simp only [Real.norm_of_nonneg (A0 x)]
  refine ⟨hA, ?_⟩
  refine le_of_tendsto (intervalIntegral_tendsto_integral hA hneg tendsto_id) ?_
  filter_upwards [eventually_ge_atTop 0] with R hR using key R hR

lemma upper {p : ℝ} (hp : 2 ≤ p) {u : ℝ → ℝ} (hu : InD p u) :
    MemLp (skorohod u) (ENNReal.ofReal p) γ ∧ normLp p (skorohod u) ≤ 24 * p * sobolev p u := by
  have hp0 : 0 < p := by linarith
  obtain ⟨h1, h2, h3⟩ := hu
  have e0 : ENNReal.ofReal p ≠ 0 := by simpa using hp0
  have etop : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have i2 : Integrable (fun x => |u x| ^ p) γ := by
    simpa [ENNReal.toReal_ofReal hp0.le] using h2.integrable_norm_rpow e0 etop
  have i3 : Integrable (fun x => |deriv u x| ^ p) γ := by
    simpa [ENNReal.toReal_ofReal hp0.le] using h3.integrable_norm_rpow e0 etop
  have i4 : Integrable (fun x => |u x| ^ p + |deriv u x| ^ p) γ := i2.add i3
  obtain ⟨j1, j2⟩ := hardy hp h1 ((integrable_g _).1 i4)
  have j1' : Integrable (fun x => |x| ^ p * |u x| ^ p) γ := (integrable_g _).2 j1
  rw [← int_g (fun x => |x| ^ p * |u x| ^ p), ← int_g (fun x => |u x| ^ p + |deriv u x| ^ p)] at j2
  set T := ∫ x, (|u x| ^ p + |deriv u x| ^ p) ∂γ with hT
  have hT0 : 0 ≤ T := integral_nonneg fun x => by positivity
  have hle : ∀ x, |skorohod u x| ^ p ≤ 2 ^ p * (|x| ^ p * |u x| ^ p + |deriv u x| ^ p) := by
    intro x
    have a1 : |skorohod u x| ≤ 2 * max (|x| * |u x|) |deriv u x| := by
      have b1 : |skorohod u x| ≤ |x| * |u x| + |deriv u x| := by
        unfold skorohod; rw [← abs_mul]; exact abs_sub _ _
      have b2 := le_max_left (|x| * |u x|) |deriv u x|
      have b3 := le_max_right (|x| * |u x|) |deriv u x|
      linarith
    refine (Real.rpow_le_rpow (abs_nonneg _) a1 hp0.le).trans ?_
    rw [Real.mul_rpow (by norm_num) (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
    have c1 : 0 ≤ (|x| * |u x|) ^ p := by positivity
    have c2 : 0 ≤ |deriv u x| ^ p := by positivity
    rcases max_choice (|x| * |u x|) |deriv u x| with h | h <;> rw [h] <;> linarith
  have csk : Continuous (skorohod u) := by
    unfold skorohod
    exact (continuous_id.mul h1.continuous).sub (h1.continuous_deriv le_rfl)
  have j3 : Integrable (fun x => 2 ^ p * (|x| ^ p * |u x| ^ p + |deriv u x| ^ p)) γ := (j1'.add i3).const_mul _
  have j4 : Integrable (fun x => |skorohod u x| ^ p) γ := by
    refine j3.mono' (csk.abs.rpow_const fun _ => Or.inr hp0.le).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (by positivity)]; exact hle x
  constructor
  · rw [← integrable_norm_rpow_iff csk.aestronglyMeasurable e0 etop, ENNReal.toReal_ofReal hp0.le]
    simpa using j4
  · have k1 : ∫ x, |skorohod u x| ^ p ∂γ ≤ 2 ^ p * (4 * (4 * p) ^ p * T + T) := by
      refine (integral_mono j4 j3 hle).trans ?_
      rw [integral_const_mul, integral_add j1' i3]
      have k2 : ∫ x, |deriv u x| ^ p ∂γ ≤ T := integral_mono i3 i4 fun x => by
        have : 0 ≤ |u x| ^ p := by positivity
        linarith
      exact mul_le_mul_of_nonneg_left (add_le_add j2 k2) (by positivity)
    have k3 : 2 ^ p * (4 * (4 * p) ^ p * T + T) ≤ (24 * p) ^ p * T := by
      have q1 : 1 ≤ (4 * p) ^ p := Real.one_le_rpow (by linarith) hp0.le
      have q2 : (9 : ℝ) ≤ 3 ^ p := by
        calc (9 : ℝ) = 3 ^ (2 : ℝ) := by norm_num
          _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) hp
      have q3 : (24 * p) ^ p = 2 ^ p * (3 ^ p * (4 * p) ^ p) := by
        rw [← Real.mul_rpow (by norm_num) (by positivity), ← Real.mul_rpow (by norm_num) (by positivity)]
        congr 1; ring
      rw [q3]
      have q4 : 9 * (4 * p) ^ p ≤ 3 ^ p * (4 * p) ^ p := mul_le_mul_of_nonneg_right q2 (by positivity)
      have q5 := mul_le_mul_of_nonneg_right (show 4 * (4 * p) ^ p + 1 ≤ 3 ^ p * (4 * p) ^ p by linarith) hT0
      have q6 := mul_le_mul_of_nonneg_left q5 (show (0 : ℝ) ≤ 2 ^ p by positivity)
      linarith
    have e : sobolev p u = T ^ (1 / p) := by unfold sobolev; rw [hT, integral_add i2 i3]
    unfold normLp
    rw [e]
    refine (Real.rpow_le_rpow (integral_nonneg fun x => Real.rpow_nonneg (abs_nonneg _) _) (k1.trans k3) (by positivity)).trans_eq ?_
    rw [Real.mul_rpow (by positivity) hT0, ← Real.rpow_mul (by positivity), mul_one_div_cancel hp0.ne', Real.rpow_one]

lemma exp_int (t : ℝ) : Integrable (fun x : ℝ => Real.exp (t * x)) γ := integrable_exp_mul_gaussianReal t

lemma exp_val (t : ℝ) : ∫ x, Real.exp (t * x) ∂γ = Real.exp (t ^ 2 / 2) := by
  have h := mgf_gaussianReal (p := γ) (X := id) (μ := 0) (v := 1) (by simp) t
  simpa [mgf] using h

lemma xexp_int (t : ℝ) : Integrable (fun x : ℝ => x * Real.exp (t * x)) γ := by
  have := integrable_pow_mul_exp_of_mem_interior_integrableExpSet (X := id) (μ := γ) (v := t) (by simp) 1
  simpa using this

lemma xexp_val (t : ℝ) : ∫ x, x * Real.exp (t * x) ∂γ = t * Real.exp (t ^ 2 / 2) := by
  have h1 := hasDerivAt_mgf (X := id) (μ := γ) (t := t) (by simp)
  have h2 : mgf id γ = fun s => Real.exp (s ^ 2 / 2) := by
    funext s; rw [← exp_val s]; rfl
  rw [h2] at h1
  have h3 : HasDerivAt (fun s : ℝ => Real.exp (s ^ 2 / 2)) (Real.exp (t ^ 2 / 2) * t) t := by
    have h4 : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
      refine (((hasDerivAt_id t).pow 2).div_const 2).congr_deriv ?_
      simp
    exact h4.exp
  have := h1.unique h3
  rw [mul_comm] at this
  exact this

lemma lower {p : ℝ} (hp : 2 ≤ p) {C : ℝ}
    (hC : ∀ u, InD p u → normLp p (skorohod u) ≤ C * sobolev p u) : p - 1 ≤ C := by
  have hp0 : 0 < p := by linarith
  have key : ∀ a : ℝ, 0 < a → (p - 1) * a ≤ C * (1 + a) := by
    intro a ha
    let u : ℝ → ℝ := fun x => Real.exp (a * x)
    have du : ∀ x, deriv u x = a * u x := fun x => by
      have : HasDerivAt u (Real.exp (a * x) * a) x := by
        simpa using (((hasDerivAt_id x).const_mul a).exp)
      rw [this.deriv, mul_comm]
    have up : ∀ x, |u x| ^ p = Real.exp (p * a * x) := fun x => by
      rw [abs_of_pos (Real.exp_pos _), ← Real.exp_mul]; congr 1; ring
    have dup : ∀ x, |deriv u x| ^ p = a ^ p * Real.exp (p * a * x) := fun x => by
      rw [du, abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _), up, abs_of_pos ha]
    have cu : ContDiff ℝ 1 u := by fun_prop
    have e0 : ENNReal.ofReal p ≠ 0 := by simpa using hp0
    have etop : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
    have hu : InD p u := by
      refine ⟨cu, ?_, ?_⟩
      · rw [← integrable_norm_rpow_iff cu.continuous.aestronglyMeasurable e0 etop, ENNReal.toReal_ofReal hp0.le]
        simpa only [Real.norm_eq_abs, up] using exp_int (p * a)
      · rw [← integrable_norm_rpow_iff (cu.continuous_deriv le_rfl).aestronglyMeasurable e0 etop,
          ENNReal.toReal_ofReal hp0.le]
        simpa only [Real.norm_eq_abs, dup] using (exp_int (p * a)).const_mul (a ^ p)
    set S := Real.exp ((p * a) ^ 2 / 2) with hS
    have hS0 : 0 < S := Real.exp_pos _
    have es : sobolev p u = (1 + a ^ p) ^ (1 / p) * S ^ (1 / p) := by
      unfold sobolev
      simp only [up, dup]
      rw [integral_const_mul, exp_val, ← hS, ← Real.mul_rpow (by positivity) hS0.le]
      congr 1; ring
    set m := (p - 1) * a with hm
    have hm0 : 0 < m := mul_pos (by linarith) ha
    have sk : ∀ x, |skorohod u x| ^ p = |x - a| ^ p * Real.exp (p * a * x) := fun x => by
      unfold skorohod
      rw [du, ← sub_mul, abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _), up]
    have tang : ∀ y : ℝ, m ^ p + p * m ^ (p - 1) * (y - m) ≤ |y| ^ p := by
      intro y
      have em : m ^ p = m ^ (p - 1) * m := by
        rw [← Real.rpow_add_one' hm0.le (by linarith)]; congr 1; ring
      rcases le_total 0 y with hy | hy
      · have b := one_add_mul_self_le_rpow_one_add (s := y / m - 1) (by have : 0 ≤ y / m := by positivity
                                                                        linarith) (p := p) (by linarith)
        rw [add_sub_cancel, Real.div_rpow hy hm0.le, le_div_iff₀ (by positivity)] at b
        rw [abs_of_nonneg hy]
        refine le_trans (le_of_eq ?_) b
        rw [em]; field_simp
      · have q : 0 ≤ |y| ^ p := by positivity
        have q1 : 0 < m ^ (p - 1) := by positivity
        rw [em]
        have q2 : m ^ (p - 1) * (m + p * (y - m)) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos q1.le (by nlinarith)
        linarith
    have isk := (upper hp hu).1
    have isk' : Integrable (fun x => |skorohod u x| ^ p) γ := by
      simpa [ENNReal.toReal_ofReal hp0.le] using isk.integrable_norm_rpow e0 etop
    have low : m ^ p * S ≤ ∫ x, |skorohod u x| ^ p ∂γ := by
      have i1 := (exp_int (p * a)).const_mul (m ^ p - p * m ^ (p - 1) * (p * a))
      have i2 := (xexp_int (p * a)).const_mul (p * m ^ (p - 1))
      calc m ^ p * S = ∫ x, ((m ^ p - p * m ^ (p - 1) * (p * a)) * Real.exp (p * a * x) +
            p * m ^ (p - 1) * (x * Real.exp (p * a * x))) ∂γ := by
            rw [integral_add i1 i2, integral_const_mul, integral_const_mul, exp_val, xexp_val, ← hS]; ring
        _ ≤ _ := by
            refine integral_mono (i1.add i2) isk' fun x => ?_
            simp only [Pi.add_apply]
            rw [sk x]
            have := mul_le_mul_of_nonneg_right (tang (x - a)) (Real.exp_pos (p * a * x)).le
            refine le_trans (le_of_eq ?_) this
            have : x - a - m = x - p * a := by rw [hm]; ring
            rw [this]; ring
    have h1 : m * S ^ (1 / p) ≤ normLp p (skorohod u) := by
      unfold normLp
      refine le_trans (le_of_eq ?_) (Real.rpow_le_rpow (by positivity) low (by positivity))
      rw [Real.mul_rpow (by positivity) hS0.le, ← Real.rpow_mul hm0.le, mul_one_div_cancel hp0.ne', Real.rpow_one]
    have h2 := h1.trans (hC u hu)
    rw [es, ← mul_assoc] at h2
    have h3 : m ≤ C * (1 + a ^ p) ^ (1 / p) := le_of_mul_le_mul_right h2 (by positivity)
    have hC0 : 0 ≤ C := by
      by_contra hneg
      push Not at hneg
      have : C * (1 + a ^ p) ^ (1 / p) < 0 := mul_neg_of_neg_of_pos hneg (by positivity)
      linarith
    refine h3.trans (mul_le_mul_of_nonneg_left ?_ hC0)
    have h4 : 1 + a ^ p ≤ (1 + a) ^ p := by
      have := NNReal.add_rpow_le_rpow_add (p := p) 1 a.toNNReal (by linarith)
      have h5 := NNReal.coe_le_coe.2 this
      simpa [Real.coe_toNNReal a ha.le] using h5
    refine (Real.rpow_le_rpow (by positivity) h4 (by positivity)).trans_eq ?_
    rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hp0.ne', Real.rpow_one]
  by_contra hlt
  push Not at hlt
  have hd : 0 < p - 1 - C := by linarith
  have hC0 : 0 < C + 1 := by
    have := key 1 one_pos
    linarith
  have h := key ((C + 1) / (p - 1 - C)) (by positivity)
  have e : (p - 1 - C) * ((C + 1) / (p - 1 - C)) = C + 1 := by field_simp
  linarith
end W30H

open OMA.S_mo_396536_c2 W30H in
theorem OMA.solution : type_of% @OMA.S_mo_396536_c2.main := by
  intro p hp
  exact ⟨fun u hu => upper hp hu, fun C hC => lower hp hC⟩
