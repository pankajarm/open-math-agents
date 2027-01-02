import OMAStatements.S_mo_463464_c2

/-!
Proof of `OMA.S_mo_463464_c2.main`:
1. `L^2` normalization of the Mexican hat wavelet (`normConst * mexicanHat` has unit `L^2` norm),
   preserving the proof from `proofs/mo-463464.lean` by @Interne52105110 (PR #203579).
2. Exact Fourier transform `waveletFourier mexicanHat f =
   4 * pi^2 * sqrt(2 * pi) * f^2 * exp(-2 * pi^2 * f^2)` via the complex antiderivative
   `G(t) = (t - 2 * pi * i * f) * exp(-t^2 / 2 - 2 * pi * i * f * t)` and `fourierIntegral_gaussian`.
3. Integrability on `(0, ∞)` and exact value `C_g(mexicanHat) = pi` via the antiderivative
   `H(f) = -pi * (1 + 4 * pi^2 * f^2) * exp(-4 * pi^2 * f^2)`.
4. Scaling by `normConst^2 = 4 / (3 * sqrt(pi))` gives integrability and
   `C_g(normConst * mexicanHat) = 4 * sqrt(pi) / 3`.

Credit: @pankajarm (corrected edition and admissibility proof); preserves the `L^2` normalization
proof from `proofs/mo-463464.lean` by @Interne52105110 (PR #203579).
-/

noncomputable section

namespace OMA.Mo463464C2

open OMA.S_mo_463464_c2

private lemma normConst_sq : normConst ^ 2 = 4 / (3 * Real.sqrt Real.pi) := by
  have hpi : (Real.pi ^ ((1 : ℝ) / 4)) ^ 2 = Real.sqrt Real.pi := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le, Real.sqrt_eq_rpow]
    norm_num
  rw [normConst, div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), hpi]
  ring

private lemma part1 : ∫ t : ℝ, (normConst * mexicanHat t) ^ 2 = 1 := by
  have hI : ∀ n : ℕ, MeasureTheory.Integrable (fun x : ℝ => x ^ n * Real.exp (-1 * x ^ 2)) := by
    intro n
    have h := integrable_rpow_mul_exp_neg_mul_sq (b := 1) one_pos (s := (n : ℝ))
      (by have : (0 : ℝ) ≤ n := n.cast_nonneg; linarith)
    rw [show (fun x : ℝ => x ^ n * Real.exp (-1 * x ^ 2)) =
        fun x : ℝ => x ^ (n : ℝ) * Real.exp (-1 * x ^ 2) from
          funext fun x => by rw [Real.rpow_natCast]]
    exact h
  have I1 : MeasureTheory.Integrable (fun t : ℝ => 3 / 4 * Real.exp (-1 * t ^ 2)) :=
    (integrable_exp_neg_mul_sq one_pos).const_mul (3 / 4)
  have I2 : MeasureTheory.Integrable
      (fun t : ℝ => (1 / 4 - 2 * t ^ 2 + t ^ 4) * Real.exp (-1 * t ^ 2)) :=
    ((((hI 0).const_mul (1 / 4)).sub ((hI 2).const_mul 2)).add (hI 4)).congr
      (Filter.Eventually.of_forall fun t => by
        simp only [Pi.add_apply, Pi.sub_apply]
        ring)
  have IG : MeasureTheory.Integrable
      (fun t : ℝ => (t / 4 - t ^ 3 / 2) * Real.exp (-1 * t ^ 2)) :=
    (((hI 1).const_mul (1 / 4)).sub ((hI 3).const_mul (1 / 2))).congr
      (Filter.Eventually.of_forall fun t => by
        simp only [Pi.sub_apply]
        ring)
  have hderiv : ∀ x : ℝ, HasDerivAt (fun t : ℝ => (t / 4 - t ^ 3 / 2) * Real.exp (-1 * t ^ 2))
      ((1 / 4 - 2 * x ^ 2 + x ^ 4) * Real.exp (-1 * x ^ 2)) x := by
    intro x
    have hq : HasDerivAt (fun t : ℝ => -1 * t ^ 2) (-1 * (2 * x)) x := by
      refine ((hasDerivAt_pow 2 x).const_mul (-1)).congr_deriv ?_
      rw [Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 from rfl, pow_one]
    have hp : HasDerivAt (fun t : ℝ => t / 4 - t ^ 3 / 2) (1 / 4 - 3 * x ^ 2 / 2) x := by
      refine (((hasDerivAt_id' x).div_const 4).sub ((hasDerivAt_pow 3 x).div_const 2)).congr_deriv ?_
      rw [Nat.cast_ofNat, show (3 : ℕ) - 1 = 2 from rfl]
    refine (hp.mul hq.exp).congr_deriv ?_
    ring
  have hG : ∫ t : ℝ, (1 / 4 - 2 * t ^ 2 + t ^ 4) * Real.exp (-1 * t ^ 2) = 0 :=
    MeasureTheory.integral_eq_zero_of_hasDerivAt_of_integrable hderiv I2 IG
  have hpt : ∀ t : ℝ, (normConst * mexicanHat t) ^ 2 =
      normConst ^ 2 * (3 / 4 * Real.exp (-1 * t ^ 2) +
        (1 / 4 - 2 * t ^ 2 + t ^ 4) * Real.exp (-1 * t ^ 2)) := by
    intro t
    have he : Real.exp (-t ^ 2 / 2) ^ 2 = Real.exp (-1 * t ^ 2) := by
      rw [sq, ← Real.exp_add]
      congr 1
      ring
    rw [mexicanHat, mul_pow, mul_pow, he]
    ring
  have hs : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos
  rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hpt),
    MeasureTheory.integral_const_mul, MeasureTheory.integral_add I1 I2,
    MeasureTheory.integral_const_mul, integral_gaussian, hG, normConst_sq,
    div_one, add_zero, div_mul_eq_mul_div,
    div_eq_one_iff_eq (ne_of_gt (mul_pos (by norm_num) hs))]
  ring

private lemma integrable_abs_pow_mul_exp_neg_half (n : ℕ) :
    MeasureTheory.Integrable (fun t : ℝ => |t| ^ n * Real.exp (-(1 / 2 : ℝ) * t ^ 2)) := by
  have h := integrable_rpow_mul_exp_neg_mul_sq (b := (1 / 2 : ℝ)) (by norm_num) (s := (n : ℝ))
    (by have : (0 : ℝ) ≤ n := n.cast_nonneg; linarith)
  have h0 : MeasureTheory.Integrable (fun t : ℝ => t ^ n * Real.exp (-(1 / 2 : ℝ) * t ^ 2)) := by
    refine h.congr (Filter.Eventually.of_forall fun t => ?_)
    dsimp only
    rw [Real.rpow_natCast]
  refine h0.norm.congr (Filter.Eventually.of_forall fun t => ?_)
  dsimp only
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]

private lemma part2 : ∀ f : ℝ, waveletFourier mexicanHat f =
    ((4 * Real.pi ^ 2 * Real.sqrt (2 * Real.pi) * f ^ 2 *
      Real.exp (-2 * Real.pi ^ 2 * f ^ 2) : ℝ) : ℂ) := by
  intro f
  let c : ℂ := 2 * (Real.pi : ℂ) * Complex.I * (f : ℂ)
  let E : ℝ → ℂ := fun t => Complex.exp (-((t : ℂ) ^ 2) / 2 - c * (t : ℂ))
  let G : ℝ → ℂ := fun t => ((t : ℂ) - c) * E t
  let G' : ℝ → ℂ := fun t => (1 - (t : ℂ) ^ 2 + c ^ 2) * E t
  have hE_norm : ∀ t : ℝ, ‖E t‖ = Real.exp (-(1 / 2 : ℝ) * t ^ 2) := by
    intro t
    rw [Complex.norm_exp]
    congr 1
    have hre : (-((t : ℂ) ^ 2) / 2 - c * (t : ℂ)).re = -(1 / 2 : ℝ) * t ^ 2 := by
      simp only [c, Complex.sub_re, Complex.div_ofNat_re, Complex.neg_re,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
        Complex.I_im, sq, Complex.re_ofNat, Complex.im_ofNat]
      ring
    exact hre
  have hE_cont : Continuous E := by
    dsimp only [E]
    exact ((Complex.continuous_ofReal.pow 2).neg.div_const 2 |>.sub
      (continuous_const.mul Complex.continuous_ofReal)).cexp
  have hE_int : MeasureTheory.Integrable E := by
    refine (integrable_exp_neg_mul_sq (b := (1 / 2 : ℝ)) (by norm_num)).mono'
      hE_cont.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
    rw [hE_norm t]
  have hG_int : MeasureTheory.Integrable G := by
    have hG_cont : Continuous G :=
      (Complex.continuous_ofReal.sub continuous_const).mul hE_cont
    have hdom : MeasureTheory.Integrable
        (fun t : ℝ => (|t| ^ 1 * Real.exp (-(1 / 2 : ℝ) * t ^ 2)) +
          ‖c‖ * Real.exp (-(1 / 2 : ℝ) * t ^ 2)) :=
      (integrable_abs_pow_mul_exp_neg_half 1).add
        ((integrable_exp_neg_mul_sq (b := (1 / 2 : ℝ)) (by norm_num)).const_mul ‖c‖)
    refine hdom.mono' hG_cont.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
    dsimp only [G]
    rw [norm_mul, hE_norm t, pow_one]
    have htri : ‖(t : ℂ) - c‖ ≤ |t| + ‖c‖ := by
      calc ‖(t : ℂ) - c‖ ≤ ‖(t : ℂ)‖ + ‖c‖ := norm_sub_le _ _
        _ = |t| + ‖c‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
    have hexp_nn : 0 ≤ Real.exp (-(1 / 2 : ℝ) * t ^ 2) := (Real.exp_pos _).le
    nlinarith
  have hG'_int : MeasureTheory.Integrable G' := by
    have hG'_cont : Continuous G' :=
      ((continuous_const.sub (Complex.continuous_ofReal.pow 2)).add continuous_const).mul hE_cont
    have hdom : MeasureTheory.Integrable
        (fun t : ℝ => (1 + ‖c ^ 2‖) * Real.exp (-(1 / 2 : ℝ) * t ^ 2) +
          |t| ^ 2 * Real.exp (-(1 / 2 : ℝ) * t ^ 2)) :=
      ((integrable_exp_neg_mul_sq (b := (1 / 2 : ℝ)) (by norm_num)).const_mul (1 + ‖c ^ 2‖)).add
        (integrable_abs_pow_mul_exp_neg_half 2)
    refine hdom.mono' hG'_cont.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
    dsimp only [G']
    rw [norm_mul, hE_norm t]
    have htri : ‖(1 : ℂ) - (t : ℂ) ^ 2 + c ^ 2‖ ≤ (1 + ‖c ^ 2‖) + |t| ^ 2 := by
      calc ‖(1 : ℂ) - (t : ℂ) ^ 2 + c ^ 2‖
          ≤ ‖(1 : ℂ) - (t : ℂ) ^ 2‖ + ‖c ^ 2‖ := norm_add_le _ _
        _ ≤ (‖(1 : ℂ)‖ + ‖(t : ℂ) ^ 2‖) + ‖c ^ 2‖ := by
            linarith [norm_sub_le (1 : ℂ) ((t : ℂ) ^ 2)]
        _ = (1 + ‖c ^ 2‖) + |t| ^ 2 := by
            rw [norm_one, norm_pow, Complex.norm_real, Real.norm_eq_abs]; ring
    have hexp_nn : 0 ≤ Real.exp (-(1 / 2 : ℝ) * t ^ 2) := (Real.exp_pos _).le
    nlinarith
  have hderiv : ∀ t : ℝ, HasDerivAt G (G' t) t := by
    intro t
    have h_ofR : HasDerivAt (fun x : ℝ => (x : ℂ)) (1 : ℂ) t := Complex.ofRealCLM.hasDerivAt
    have h_lin : HasDerivAt (fun x : ℝ => (x : ℂ) - c) (1 : ℂ) t :=
      h_ofR.sub_const c
    have h_exp_arg : HasDerivAt (fun x : ℝ => -((x : ℂ) ^ 2) / 2 - c * (x : ℂ))
        (-(t : ℂ) - c) t := by
      have hsq : HasDerivAt (fun x : ℝ => (x : ℂ) ^ 2) (2 * (t : ℂ)) t := by
        refine (h_ofR.pow 2).congr_deriv ?_
        simp
      have h1 : HasDerivAt (fun x : ℝ => -((x : ℂ) ^ 2) / 2) (-(2 * (t : ℂ)) / 2) t :=
        (hsq.neg).div_const 2
      have h2 : HasDerivAt (fun x : ℝ => c * (x : ℂ)) (c * 1) t := h_ofR.const_mul c
      refine (h1.sub h2).congr_deriv ?_
      ring
    refine (h_lin.mul h_exp_arg.cexp).congr_deriv ?_
    dsimp only [G', E]
    ring
  have hG'_zero : ∫ t : ℝ, G' t = 0 :=
    MeasureTheory.integral_eq_zero_of_hasDerivAt_of_integrable hderiv hG'_int hG_int
  have hc_sq : c ^ 2 = -((4 * Real.pi ^ 2 * f ^ 2 : ℝ) : ℂ) := by
    dsimp only [c]
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  have hE_split : ∀ t : ℝ,
      (mexicanHat t : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * f * t) =
        ((4 * Real.pi ^ 2 * f ^ 2 : ℝ) : ℂ) * E t + G' t := by
    intro t
    have hexp_mul : Complex.exp (-((t : ℂ) ^ 2) / 2) *
        Complex.exp (-2 * Real.pi * Complex.I * f * t) = E t := by
      rw [← Complex.exp_add]
      dsimp only [E, c]
      congr 1
      ring
    dsimp only [mexicanHat, G']
    push_cast
    rw [mul_assoc, hexp_mul, hc_sq]
    push_cast
    ring
  have hInt_E_mul : MeasureTheory.Integrable
      (fun t : ℝ => ((4 * Real.pi ^ 2 * f ^ 2 : ℝ) : ℂ) * E t) :=
    hE_int.const_mul _
  have hgauss : ∫ t : ℝ, E t =
      ((Real.sqrt (2 * Real.pi) * Real.exp (-2 * Real.pi ^ 2 * f ^ 2) : ℝ) : ℂ) := by
    have hE_eq : ∀ t : ℝ, E t =
        Complex.exp (Complex.I * ((-2 * Real.pi * f : ℝ) : ℂ) * (t : ℂ)) *
          Complex.exp (-((1 / 2 : ℂ)) * (t : ℂ) ^ 2) := by
      intro t
      rw [← Complex.exp_add]
      dsimp only [E, c]
      congr 1
      push_cast
      ring
    rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hE_eq)]
    have hb : 0 < ((1 / 2 : ℂ)).re := by norm_num
    rw [fourierIntegral_gaussian hb ((-2 * Real.pi * f : ℝ) : ℂ)]
    have h1 : ((Real.pi : ℂ) / (1 / 2 : ℂ)) ^ (1 / 2 : ℂ) = ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) := by
      have hdiv : (Real.pi : ℂ) / (1 / 2 : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by
        push_cast; ring
      rw [hdiv, Real.sqrt_eq_rpow]
      have hnn : (0 : ℝ) ≤ 2 * Real.pi := by positivity
      rw [Complex.ofReal_cpow hnn]
      norm_num
    have h2 : Complex.exp (-((-2 * Real.pi * f : ℝ) : ℂ) ^ 2 / (4 * (1 / 2 : ℂ))) =
        ((Real.exp (-2 * Real.pi ^ 2 * f ^ 2) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp]
      congr 1
      push_cast
      ring
    rw [h1, h2]
    push_cast
    rfl
  dsimp only [waveletFourier]
  rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hE_split),
    MeasureTheory.integral_add hInt_E_mul hG'_int, hG'_zero, add_zero,
    MeasureTheory.integral_const_mul, hgauss]
  push_cast
  ring

private lemma part3 :
    MeasureTheory.IntegrableOn (fun f : ℝ => ‖waveletFourier mexicanHat f‖ ^ 2 / f) (Set.Ioi 0) ∧
      admissibilityConst mexicanHat = Real.pi := by
  let g : ℝ → ℝ := fun f => 32 * Real.pi ^ 5 * f ^ 3 * Real.exp (-4 * Real.pi ^ 2 * f ^ 2)
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have hg_eq : ∀ f ∈ Set.Ioi (0 : ℝ), ‖waveletFourier mexicanHat f‖ ^ 2 / f = g f := by
    intro f hf
    have hf_pos : 0 < f := hf
    rw [part2 f, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hsq_sqrt : Real.sqrt (2 * Real.pi) ^ 2 = 2 * Real.pi :=
      Real.sq_sqrt (by positivity)
    have hexp_sq : Real.exp (-2 * Real.pi ^ 2 * f ^ 2) ^ 2 =
        Real.exp (-4 * Real.pi ^ 2 * f ^ 2) := by
      rw [sq, ← Real.exp_add]
      congr 1
      ring
    dsimp only [g]
    have hpow : (4 * Real.pi ^ 2 * Real.sqrt (2 * Real.pi) * f ^ 2 *
        Real.exp (-2 * Real.pi ^ 2 * f ^ 2)) ^ 2 =
        32 * Real.pi ^ 5 * f ^ 4 * Real.exp (-4 * Real.pi ^ 2 * f ^ 2) := by
      calc (4 * Real.pi ^ 2 * Real.sqrt (2 * Real.pi) * f ^ 2 *
            Real.exp (-2 * Real.pi ^ 2 * f ^ 2)) ^ 2
          = 16 * Real.pi ^ 4 * Real.sqrt (2 * Real.pi) ^ 2 * f ^ 4 *
              Real.exp (-2 * Real.pi ^ 2 * f ^ 2) ^ 2 := by ring
        _ = 16 * Real.pi ^ 4 * (2 * Real.pi) * f ^ 4 *
              Real.exp (-4 * Real.pi ^ 2 * f ^ 2) := by rw [hsq_sqrt, hexp_sq]
        _ = 32 * Real.pi ^ 5 * f ^ 4 * Real.exp (-4 * Real.pi ^ 2 * f ^ 2) := by ring
    rw [hpow]
    field_simp [hf_pos.ne']
  have hg_int_univ : MeasureTheory.Integrable g := by
    have hbase := integrable_rpow_mul_exp_neg_mul_sq (b := 4 * Real.pi ^ 2) (by positivity)
      (s := (3 : ℝ)) (by norm_num)
    have hcast : MeasureTheory.Integrable
        (fun f : ℝ => f ^ 3 * Real.exp (-(4 * Real.pi ^ 2) * f ^ 2)) := by
      refine hbase.congr (Filter.Eventually.of_forall fun f => ?_)
      dsimp only
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    refine (hcast.const_mul (32 * Real.pi ^ 5)).congr (Filter.Eventually.of_forall fun f => ?_)
    dsimp only [g]
    ring_nf
  have hg_int : MeasureTheory.IntegrableOn g (Set.Ioi 0) := hg_int_univ.integrableOn
  have hint : MeasureTheory.IntegrableOn
      (fun f : ℝ => ‖waveletFourier mexicanHat f‖ ^ 2 / f) (Set.Ioi 0) :=
    hg_int.congr_fun (fun f hf => (hg_eq f hf).symm) measurableSet_Ioi
  refine ⟨hint, ?_⟩
  dsimp only [admissibilityConst]
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hg_eq]
  let H : ℝ → ℝ := fun f => -Real.pi * (1 + 4 * Real.pi ^ 2 * f ^ 2) *
    Real.exp (-4 * Real.pi ^ 2 * f ^ 2)
  have hH_deriv : ∀ f ∈ Set.Ici (0 : ℝ), HasDerivAt H (g f) f := by
    intro f _
    have hq : HasDerivAt (fun x : ℝ => -4 * Real.pi ^ 2 * x ^ 2) (-8 * Real.pi ^ 2 * f) f := by
      refine ((hasDerivAt_pow 2 f).const_mul (-4 * Real.pi ^ 2)).congr_deriv ?_
      rw [Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 from rfl, pow_one]
      ring
    have hp : HasDerivAt (fun x : ℝ => -Real.pi * (1 + 4 * Real.pi ^ 2 * x ^ 2))
        (-8 * Real.pi ^ 3 * f) f := by
      have hsq : HasDerivAt (fun x : ℝ => 4 * Real.pi ^ 2 * x ^ 2) (8 * Real.pi ^ 2 * f) f := by
        refine ((hasDerivAt_pow 2 f).const_mul (4 * Real.pi ^ 2)).congr_deriv ?_
        rw [Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 from rfl, pow_one]
        ring
      refine (((hasDerivAt_const f (1 : ℝ)).add hsq).const_mul (-Real.pi)).congr_deriv ?_
      ring
    refine (hp.mul hq.exp).congr_deriv ?_
    dsimp only [g]
    ring
  have hH_tendsto : Filter.Tendsto H Filter.atTop (nhds 0) := by
    have hquad : Filter.Tendsto (fun f : ℝ => 4 * Real.pi ^ 2 * f ^ 2)
        Filter.atTop Filter.atTop := by
      have hsq : Filter.Tendsto (fun f : ℝ => f ^ 2) Filter.atTop Filter.atTop :=
        Filter.tendsto_pow_atTop (by norm_num)
      exact Filter.Tendsto.const_mul_atTop (by positivity) hsq
    have ht0 : Filter.Tendsto (fun f : ℝ => Real.exp (-(4 * Real.pi ^ 2 * f ^ 2)))
        Filter.atTop (nhds 0) :=
      (Real.tendsto_exp_neg_atTop_nhds_zero).comp hquad
    have ht1 : Filter.Tendsto
        (fun f : ℝ => (4 * Real.pi ^ 2 * f ^ 2) ^ 1 * Real.exp (-(4 * Real.pi ^ 2 * f ^ 2)))
        Filter.atTop (nhds 0) :=
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hquad
    have hsum : Filter.Tendsto
        (fun f : ℝ => -Real.pi * (Real.exp (-(4 * Real.pi ^ 2 * f ^ 2)) +
          (4 * Real.pi ^ 2 * f ^ 2) ^ 1 * Real.exp (-(4 * Real.pi ^ 2 * f ^ 2))))
        Filter.atTop (nhds (-Real.pi * (0 + 0))) :=
      (ht0.add ht1).const_mul (-Real.pi)
    rw [add_zero, mul_zero] at hsum
    refine hsum.congr fun f => ?_
    dsimp only [H]
    rw [pow_one]
    have harg : -(4 * Real.pi ^ 2 * f ^ 2) = -4 * Real.pi ^ 2 * f ^ 2 := by ring
    rw [harg]
    ring
  rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hH_deriv hg_int hH_tendsto]
  dsimp only [H]
  simp

private lemma part4 :
    MeasureTheory.IntegrableOn
      (fun f : ℝ => ‖waveletFourier (fun t => normConst * mexicanHat t) f‖ ^ 2 / f) (Set.Ioi 0) ∧
      admissibilityConst (fun t => normConst * mexicanHat t) = 4 * Real.sqrt Real.pi / 3 := by
  have hscale : ∀ f : ℝ, waveletFourier (fun t => normConst * mexicanHat t) f =
      (normConst : ℂ) * waveletFourier mexicanHat f := by
    intro f
    dsimp only [waveletFourier]
    have hpt : ∀ t : ℝ, ((normConst * mexicanHat t : ℝ) : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I * f * t) =
        (normConst : ℂ) * ((mexicanHat t : ℂ) *
          Complex.exp (-2 * Real.pi * Complex.I * f * t)) := by
      intro t; push_cast; ring
    rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hpt),
      MeasureTheory.integral_const_mul]
  have hpt_norm : ∀ f : ℝ,
      ‖waveletFourier (fun t => normConst * mexicanHat t) f‖ ^ 2 / f =
        normConst ^ 2 * (‖waveletFourier mexicanHat f‖ ^ 2 / f) := by
    intro f
    rw [hscale f, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, mul_div_assoc]
  have hint : MeasureTheory.IntegrableOn
      (fun f : ℝ => ‖waveletFourier (fun t => normConst * mexicanHat t) f‖ ^ 2 / f) (Set.Ioi 0) :=
    MeasureTheory.IntegrableOn.congr_fun (part3.1.const_mul (normConst ^ 2))
      (fun f _ => (hpt_norm f).symm) measurableSet_Ioi
  refine ⟨hint, ?_⟩
  dsimp only [admissibilityConst]
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (fun f _ => hpt_norm f),
    MeasureTheory.integral_const_mul]
  change normConst ^ 2 * admissibilityConst mexicanHat = 4 * Real.sqrt Real.pi / 3
  rw [part3.2, normConst_sq]
  have hs : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos
  have hsq : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
  calc 4 / (3 * Real.sqrt Real.pi) * Real.pi
      = 4 / (3 * Real.sqrt Real.pi) * (Real.sqrt Real.pi ^ 2) := by rw [hsq]
    _ = 4 * Real.sqrt Real.pi / 3 := by field_simp [hs.ne']

end OMA.Mo463464C2

theorem OMA.solution : type_of% @OMA.S_mo_463464_c2.main :=
  ⟨OMA.Mo463464C2.part1, OMA.Mo463464C2.part2, OMA.Mo463464C2.part3, OMA.Mo463464C2.part4⟩
