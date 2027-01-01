import OMAStatements.S_mo_322449_c2
import Mathlib

open OMA.S_mo_322449_c2 MeasureTheory

namespace GaussMix322449

variable {d : ℕ}

private lemma gauss_pos {σ : ℝ} (hσ : 0 < σ) (m x : E d) : 0 < gauss σ m x := by
  unfold gauss; positivity

private lemma gauss_cont (σ : ℝ) (m : E d) : Continuous (gauss σ m) := by
  unfold gauss; fun_prop

private lemma int_exp {b : ℝ} (hb : 0 < b) : Integrable (fun x : E d => Real.exp (-b * ‖x‖ ^ 2)) := by
  by_contra h
  have h1 := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := E d) hb
  rw [integral_undef h] at h1
  have : 0 < (Real.pi / b) ^ (Module.finrank ℝ (E d) / 2 : ℝ) :=
    Real.rpow_pos_of_pos (div_pos Real.pi_pos hb) _
  linarith

private lemma gauss_eq (σ : ℝ) (m x : E d) :
    gauss σ m x = (√(2 * Real.pi * σ ^ 2) ^ d)⁻¹ * Real.exp (-(1 / (2 * σ ^ 2)) * ‖x - m‖ ^ 2) := by
  unfold gauss; congr 2; ring

private lemma int_gauss {σ : ℝ} (hσ : 0 < σ) (m : E d) : Integrable (gauss σ m) := by
  have h := ((int_exp (d := d) (b := 1 / (2 * σ ^ 2)) (by positivity)).comp_sub_right m).const_mul
    (√(2 * Real.pi * σ ^ 2) ^ d)⁻¹
  exact h.congr (Filter.Eventually.of_forall fun x => (gauss_eq σ m x).symm)

private lemma integral_gauss {σ : ℝ} (hσ : 0 < σ) (m : E d) : ∫ x, gauss σ m x = 1 := by
  simp_rw [gauss_eq]
  rw [integral_const_mul, integral_sub_right_eq_self (fun x : E d =>
    Real.exp (-(1 / (2 * σ ^ 2)) * ‖x‖ ^ 2)) m,
    GaussianFourier.integral_rexp_neg_mul_sq_norm (by positivity)]
  have h1 : Real.pi / (1 / (2 * σ ^ 2)) = 2 * Real.pi * σ ^ 2 := by field_simp
  have h2 : (0 : ℝ) < 2 * Real.pi * σ ^ 2 := by positivity
  rw [h1, Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast h2.le]
  have h3 : (Module.finrank ℝ (E d) / 2 : ℝ) = 1 / 2 * (d : ℝ) := by simp; ring
  rw [h3]
  exact inv_mul_cancel₀ (Real.rpow_pos_of_pos h2 _).ne'

private lemma int_sq {σ : ℝ} (hσ : 0 < σ) (m : E d) :
    Integrable (fun x => ‖x - m‖ ^ 2 * gauss σ m x) := by
  have h := ((int_exp (d := d) (b := 1 / (4 * σ ^ 2)) (by positivity)).comp_sub_right m).const_mul
    ((√(2 * Real.pi * σ ^ 2) ^ d)⁻¹ * (4 * σ ^ 2))
  refine h.mono' ((by fun_prop : Continuous fun x : E d => ‖x - m‖ ^ 2).mul
    (gauss_cont σ m)).aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
  have h0 := (gauss_pos hσ m x).le
  rw [Real.norm_of_nonneg (by positivity), gauss_eq]
  set t := 1 / (4 * σ ^ 2) * ‖x - m‖ ^ 2 with ht
  have e1 : -(1 / (2 * σ ^ 2)) * ‖x - m‖ ^ 2 = -t + -t := by rw [ht]; field_simp; ring
  have e2 : -(1 / (4 * σ ^ 2)) * ‖x - m‖ ^ 2 = -t := by rw [ht]; ring
  have e3 : ‖x - m‖ ^ 2 = 4 * σ ^ 2 * t := by rw [ht]; field_simp
  rw [e1, e2, e3, Real.exp_add]
  have h4 : t * Real.exp (-t) ≤ 1 := by
    have := Real.add_one_le_exp t
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    linarith
  have h5 : 0 ≤ (√(2 * Real.pi * σ ^ 2) ^ d)⁻¹ * (4 * σ ^ 2) * Real.exp (-t) := by positivity
  calc _ = (√(2 * Real.pi * σ ^ 2) ^ d)⁻¹ * (4 * σ ^ 2) * Real.exp (-t) * (t * Real.exp (-t)) := by
        ring
    _ ≤ _ := mul_le_of_le_one_right h5 h4

private lemma gauss_deriv {σ : ℝ} (hσ : 0 < σ) (m x v : E d) :
    DifferentiableAt ℝ (gauss σ m) x ∧
      fderiv ℝ (gauss σ m) x v = -(σ ^ 2)⁻¹ * (inner ℝ (x - m) v * gauss σ m x) := by
  have h1 : HasFDerivAt (fun x : E d => ‖x - m‖ ^ 2) _ x := ((hasFDerivAt_id x).sub_const m).norm_sq
  have h2 := ((h1.const_mul (-(1 / (2 * σ ^ 2)))).exp).const_mul (√(2 * Real.pi * σ ^ 2) ^ d)⁻¹
  have e : gauss σ m = fun x => (√(2 * Real.pi * σ ^ 2) ^ d)⁻¹ *
      Real.exp (-(1 / (2 * σ ^ 2)) * ‖x - m‖ ^ 2) := funext (gauss_eq σ m)
  rw [e]
  refine ⟨h2.differentiableAt, ?_⟩
  refine (congrArg (fun L : E d →L[ℝ] ℝ => L v) h2.fderiv).trans ?_
  simp
  field_simp
  exact (inner_sub_left _ _ _).symm

/-- Gaussian integration by parts in the direction `v`. -/
private lemma stein {σ : ℝ} (hσ : 0 < σ) (m v : E d) {f : E d → ℝ} (hf : Differentiable ℝ f)
    (h1 : Integrable (fun x => fderiv ℝ f x v * gauss σ m x))
    (h2 : Integrable (fun x => f x * (inner ℝ (x - m) v * gauss σ m x)))
    (h3 : Integrable (fun x => f x * gauss σ m x)) :
    ∫ x, f x * (inner ℝ (x - m) v * gauss σ m x) = σ ^ 2 * ∫ x, fderiv ℝ f x v * gauss σ m x := by
  have e : ∀ x, f x * fderiv ℝ (gauss σ m) x v =
      -(σ ^ 2)⁻¹ * (f x * (inner ℝ (x - m) v * gauss σ m x)) := fun x => by
    rw [(gauss_deriv hσ m x v).2]; ring
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure (E d)))
    (f := f) (g := gauss σ m) (v := v) h1
    ((h2.const_mul (-(σ ^ 2)⁻¹)).congr (Filter.Eventually.of_forall fun x => (e x).symm)) h3
    (fun x _ => hf x) (fun x _ => (gauss_deriv hσ m x v).1)
  simp_rw [e] at h
  rw [integral_const_mul] at h
  have h4 : σ ^ 2 ≠ 0 := by positivity
  have h5 : (σ ^ 2)⁻¹ * ∫ x, f x * (inner ℝ (x - m) v * gauss σ m x) =
      ∫ x, fderiv ℝ f x v * gauss σ m x := by linarith
  rw [← h5, mul_inv_cancel_left₀ h4]

private lemma inner_bd (a v : E d) : |inner ℝ a v| ≤ ‖a‖ ^ 2 + ‖v‖ ^ 2 := by
  have := abs_real_inner_le_norm a v
  nlinarith [sq_nonneg (‖a‖ - ‖v‖), sq_nonneg ‖a‖, sq_nonneg ‖v‖]

private lemma int_lin {σ : ℝ} (hσ : 0 < σ) (m v : E d) :
    Integrable (fun x => inner ℝ (x - m) v * gauss σ m x) := by
  refine ((int_sq hσ m).add ((int_gauss hσ m).const_mul (‖v‖ ^ 2))).mono'
    ((by fun_prop : Continuous fun x : E d => (inner ℝ (x - m) v : ℝ)).mul
    (gauss_cont σ m)).aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
  have h0 := (gauss_pos hσ m x).le
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h0]
  have := mul_le_mul_of_nonneg_right (inner_bd (x - m) v) h0
  simpa [add_mul] using this

private lemma int_quad {σ : ℝ} (hσ : 0 < σ) (m v : E d) :
    Integrable (fun x => inner ℝ (x - m) v * (inner ℝ (x - m) v * gauss σ m x)) := by
  refine ((int_sq hσ m).const_mul (‖v‖ ^ 2)).mono'
    ((by fun_prop : Continuous fun x : E d => (inner ℝ (x - m) v : ℝ)).mul
      ((by fun_prop : Continuous fun x : E d => (inner ℝ (x - m) v : ℝ)).mul
    (gauss_cont σ m))).aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
  have h0 := (gauss_pos hσ m x).le
  have h1 : (inner ℝ (x - m) v : ℝ) ^ 2 ≤ (‖x - m‖ * ‖v‖) ^ 2 :=
    sq_le_sq.2 ((abs_real_inner_le_norm _ _).trans (le_abs_self _))
  rw [← mul_assoc, Real.norm_of_nonneg (mul_nonneg (mul_self_nonneg _) h0)]
  have := mul_le_mul_of_nonneg_right h1 h0
  nlinarith

/-- First and second moment of a Gaussian in the direction `v`. -/
private lemma moment1 {σ : ℝ} (hσ : 0 < σ) (m v : E d) :
    ∫ x, inner ℝ (x - m) v * gauss σ m x = 0 := by
  have := stein hσ m v (f := fun _ => 1) (by fun_prop) (by simp) (by simpa using int_lin hσ m v)
    (by simpa using int_gauss hσ m)
  simpa using this

private lemma moment2 {σ : ℝ} (hσ : 0 < σ) (m v : E d) :
    ∫ x, inner ℝ (x - m) v * (inner ℝ (x - m) v * gauss σ m x) = σ ^ 2 * ‖v‖ ^ 2 := by
  have hd : ∀ x, fderiv ℝ (fun x : E d => (inner ℝ (x - m) v : ℝ)) x v = ‖v‖ ^ 2 := by
    intro x
    have h := ((hasFDerivAt_id x).sub_const m).inner ℝ (hasFDerivAt_const v x)
    refine (congrArg (fun L : E d →L[ℝ] ℝ => L v) h.fderiv).trans ?_
    simp
  have := stein hσ m v (f := fun x => inner ℝ (x - m) v)
    ((differentiable_id.sub_const m).inner ℝ (differentiable_const v))
    (by simpa only [hd] using (int_gauss hσ m).const_mul (‖v‖ ^ 2)) (int_quad hσ m v) (int_lin hσ m v)
  rw [this]
  simp only [hd]
  rw [integral_const_mul, integral_gauss hσ, mul_one]

/-- Second moment about another centre. -/
private lemma moment2c {σ : ℝ} (hσ : 0 < σ) (m c v : E d) :
    Integrable (fun x => gauss σ m x * (inner ℝ (x - c) v : ℝ) ^ 2) ∧
    ∫ x, gauss σ m x * (inner ℝ (x - c) v : ℝ) ^ 2 = σ ^ 2 * ‖v‖ ^ 2 + (inner ℝ (m - c) v : ℝ) ^ 2 := by
  set a : ℝ := inner ℝ (m - c) v with ha
  have e : ∀ x, gauss σ m x * (inner ℝ (x - c) v : ℝ) ^ 2 =
      (inner ℝ (x - m) v * (inner ℝ (x - m) v * gauss σ m x) +
        2 * a * (inner ℝ (x - m) v * gauss σ m x)) + a ^ 2 * gauss σ m x := by
    intro x
    have : (inner ℝ (x - c) v : ℝ) = inner ℝ (x - m) v + a := by
      rw [ha, ← inner_add_left]; congr 1; abel
    rw [this]; ring
  simp_rw [e]
  have i1 := int_quad hσ m v
  have i2 := (int_lin hσ m v).const_mul (2 * a)
  have i3 := (int_gauss hσ m).const_mul (a ^ 2)
  have i12 : Integrable (fun x => inner ℝ (x - m) v * (inner ℝ (x - m) v * gauss σ m x) +
      2 * a * (inner ℝ (x - m) v * gauss σ m x)) := i1.add i2
  refine ⟨i12.add i3, ?_⟩
  rw [integral_add i12 i3, integral_add i1 i2, integral_const_mul, integral_const_mul,
    moment1 hσ, moment2 hσ, integral_gauss hσ]
  ring

/-- Density of the mixture. -/
private noncomputable def dens {k : ℕ} (σ : ℝ) (θ : Fin k → E d) (x : E d) : ℝ :=
  ∑ i, (1 / (k : ℝ)) * gauss σ (θ i) x

private lemma dens_nonneg {k : ℕ} {σ : ℝ} (hσ : 0 < σ) (θ : Fin k → E d) (x : E d) :
    0 ≤ dens σ θ x :=
  Finset.sum_nonneg fun i _ => mul_nonneg (by positivity) (gauss_pos hσ _ _).le

private lemma dens_cont {k : ℕ} (σ : ℝ) (θ : Fin k → E d) : Continuous (dens σ θ) := by
  unfold dens
  exact continuous_finsetSum _ fun i _ => continuous_const.mul (gauss_cont σ (θ i))

private lemma mix_int {k : ℕ} {σ : ℝ} (hσ : 0 < σ) (θ : Fin k → E d) (F : E d → ℝ) :
    (Integrable F (mixture σ θ) ↔ Integrable (fun x => dens σ θ x * F x)) ∧
    ∫ x, F x ∂(mixture σ θ) = ∫ x, dens σ θ x * F x := by
  have hm : Measurable fun x => ENNReal.ofReal (dens σ θ x) :=
    (dens_cont σ θ).measurable.ennreal_ofReal
  have hl : ∀ᵐ x ∂(volume : Measure (E d)), ENNReal.ofReal (dens σ θ x) < ⊤ :=
    Filter.Eventually.of_forall fun x => ENNReal.ofReal_lt_top
  have hr : ∀ x, (ENNReal.ofReal (dens σ θ x)).toReal = dens σ θ x := fun x =>
    ENNReal.toReal_ofReal (dens_nonneg hσ θ x)
  constructor
  · have := integrable_withDensity_iff_integrable_smul' hm hl (g := F)
    simp only [hr, smul_eq_mul] at this
    exact this
  · have := integral_withDensity_eq_integral_toReal_smul hm hl F
    simp only [hr, smul_eq_mul] at this
    exact this

private lemma amgm {S g : ℝ} (hS : 0 < S) (hg : 0 ≤ g) (a b : ℝ) :
    a * (b * g) ≤ (2 * S)⁻¹ * (g * a ^ 2) + S / 2 * (b * (b * g)) := by
  have h2 : 0 ≤ (2 * S)⁻¹ * (a - S * b) ^ 2 * g := mul_nonneg (by positivity) hg
  have h3 : (2 * S)⁻¹ * (a - S * b) ^ 2 * g =
      (2 * S)⁻¹ * (g * a ^ 2) + S / 2 * (b * (b * g)) - a * (b * g) := by field_simp; ring
  linarith

end GaussMix322449

set_option maxHeartbeats 1000000 in
open GaussMix322449 in
theorem OMA.solution : type_of% @OMA.S_mo_322449_c2.main := by
  intro d k σ θ μ T hσ hT hmap i hint c
  have hk : 0 < k := Fin.pos i
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  set S : ℝ := k + ∑ j, ‖μ j - c‖ ^ 2 / σ ^ 2 with hS
  have hSpos : 0 < S := by
    have : 0 ≤ ∑ j, ‖μ j - c‖ ^ 2 / σ ^ 2 := Finset.sum_nonneg fun j _ => by positivity
    linarith
  set D := ∫ x, gauss σ (θ i) x • fderiv ℝ T x with hD
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun v => ?_
  set w := D v with hw
  set f : E d → ℝ := fun x => inner ℝ (T x - c) w with hf
  have hfd : Differentiable ℝ f := by
    intro x
    exact ((hT x).sub_const c).inner ℝ (differentiableAt_const w)
  have hfv : ∀ x, fderiv ℝ f x v = inner ℝ (fderiv ℝ T x v) w := by
    intro x
    have h := ((hT x).hasFDerivAt.sub_const c).inner ℝ (hasFDerivAt_const w x)
    refine (congrArg (fun L : E d →L[ℝ] ℝ => L v) h.fderiv).trans ?_
    simp
  have hg0 : ∀ x, 0 ≤ gauss σ (θ i) x := fun x => (gauss_pos hσ _ x).le
  -- second moment of `f` under the mixture, by transport
  have hQint : Integrable (fun y : E d => (inner ℝ (y - c) w : ℝ) ^ 2) (mixture σ μ) ∧
      ∫ y, (inner ℝ (y - c) w : ℝ) ^ 2 ∂(mixture σ μ) ≤ σ ^ 2 * S * ‖w‖ ^ 2 / k := by
    have e : ∀ y : E d, dens σ μ y * (inner ℝ (y - c) w : ℝ) ^ 2 =
        ∑ j, 1 / (k : ℝ) * (gauss σ (μ j) y * (inner ℝ (y - c) w : ℝ) ^ 2) := by
      intro y; rw [dens, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
    have hi : ∀ j ∈ Finset.univ, Integrable (fun y : E d =>
        1 / (k : ℝ) * (gauss σ (μ j) y * (inner ℝ (y - c) w : ℝ) ^ 2)) := fun j _ =>
      (moment2c hσ (μ j) c w).1.const_mul _
    rw [(mix_int hσ μ _).1, (mix_int hσ μ _).2]
    simp_rw [e]
    refine ⟨integrable_finsetSum _ hi, ?_⟩
    rw [integral_finsetSum _ hi]
    simp_rw [integral_const_mul, (moment2c hσ (μ _) c w).2]
    rw [← Finset.mul_sum, one_div, inv_mul_eq_div]
    refine div_le_div_of_nonneg_right ?_ hk'.le
    have hb : ∀ j ∈ Finset.univ, σ ^ 2 * ‖w‖ ^ 2 + (inner ℝ (μ j - c) w : ℝ) ^ 2 ≤
        σ ^ 2 * ‖w‖ ^ 2 * (1 + ‖μ j - c‖ ^ 2 / σ ^ 2) := by
      intro j _
      have h1 : (inner ℝ (μ j - c) w : ℝ) ^ 2 ≤ (‖μ j - c‖ * ‖w‖) ^ 2 :=
        sq_le_sq.2 ((abs_real_inner_le_norm _ _).trans (le_abs_self _))
      have h2 : σ ^ 2 * ‖w‖ ^ 2 * (1 + ‖μ j - c‖ ^ 2 / σ ^ 2) =
          σ ^ 2 * ‖w‖ ^ 2 + (‖μ j - c‖ * ‖w‖) ^ 2 := by field_simp
      linarith
    refine (Finset.sum_le_sum hb).trans (le_of_eq ?_)
    rw [← Finset.mul_sum, Finset.sum_add_distrib, hS]
    simp
    ring
  have hTm : AEMeasurable T (mixture σ θ) := hT.continuous.measurable.aemeasurable
  have hsm : AEStronglyMeasurable (fun y : E d => (inner ℝ (y - c) w : ℝ) ^ 2)
      ((mixture σ θ).map T) := (by fun_prop : Continuous _).aestronglyMeasurable
  have hP1 : Integrable (fun x => dens σ θ x * f x ^ 2) := by
    rw [← (mix_int hσ θ _).1]
    have := hQint.1
    rw [← hmap, integrable_map_measure hsm hTm] at this
    exact this
  have hP2 : ∫ x, dens σ θ x * f x ^ 2 ≤ σ ^ 2 * S * ‖w‖ ^ 2 / k := by
    rw [← (mix_int hσ θ _).2]
    have := hQint.2
    rw [← hmap, integral_map hTm hsm] at this
    exact this
  -- one component has density at most `k` times the mixture density
  have hcomp : ∀ x, gauss σ (θ i) x ≤ k * dens σ θ x := by
    intro x
    rw [dens, ← Finset.mul_sum, ← mul_assoc, mul_one_div_cancel hk'.ne', one_mul]
    exact Finset.single_le_sum (f := fun j => gauss σ (θ j) x)
      (fun j _ => (gauss_pos hσ _ x).le) (Finset.mem_univ i)
  have hfc := hfd.continuous
  have hgc := gauss_cont σ (θ i)
  have hle : ∀ x, gauss σ (θ i) x * f x ^ 2 ≤ k * (dens σ θ x * f x ^ 2) := fun x => by
    have := mul_le_mul_of_nonneg_right (hcomp x) (sq_nonneg (f x))
    linarith
  have hI2 : Integrable (fun x => gauss σ (θ i) x * f x ^ 2) := by
    refine (hP1.const_mul (k : ℝ)).mono' (by fun_prop : Continuous _).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hg0 x) (sq_nonneg _))]
    exact hle x
  have hB2 : ∫ x, gauss σ (θ i) x * f x ^ 2 ≤ σ ^ 2 * S * ‖w‖ ^ 2 := by
    refine (integral_mono hI2 (hP1.const_mul (k : ℝ)) hle).trans ?_
    rw [integral_const_mul]
    calc _ ≤ (k : ℝ) * (σ ^ 2 * S * ‖w‖ ^ 2 / k) := mul_le_mul_of_nonneg_left hP2 hk'.le
      _ = _ := by field_simp
  have hq := int_quad hσ (θ i) v
  have hlc : Continuous fun x : E d => (inner ℝ (x - θ i) v : ℝ) := by fun_prop
  have hI1 : Integrable (fun x => f x * (inner ℝ (x - θ i) v * gauss σ (θ i) x)) := by
    refine (hI2.add hq).mono' (by fun_prop : Continuous _).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, ← mul_assoc, abs_mul, abs_of_nonneg (hg0 x)]
    have h1 : |f x * inner ℝ (x - θ i) v| ≤ f x ^ 2 + (inner ℝ (x - θ i) v : ℝ) ^ 2 := by
      rw [abs_le]; constructor <;>
      nlinarith [sq_nonneg (f x + inner ℝ (x - θ i) v), sq_nonneg (f x - inner ℝ (x - θ i) v),
        sq_nonneg (f x), sq_nonneg (inner ℝ (x - θ i) v : ℝ)]
    have := mul_le_mul_of_nonneg_right h1 (hg0 x)
    simp only [Pi.add_apply]
    linarith
  have hI0 : Integrable (fun x => f x * gauss σ (θ i) x) := by
    refine (hI2.add (int_gauss hσ (θ i))).mono' (by fun_prop : Continuous _).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg0 x)]
    have h1 : |f x| ≤ f x ^ 2 + 1 := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg (f x + 1), sq_nonneg (f x - 1)]
    have := mul_le_mul_of_nonneg_right h1 (hg0 x)
    simp only [Pi.add_apply]
    linarith
  -- the averaged derivative, tested against `v` and `w`
  have hDv : D v = ∫ x, (gauss σ (θ i) x • fderiv ℝ T x) v :=
    ContinuousLinearMap.integral_apply hint v
  have hIv : Integrable (fun x => (gauss σ (θ i) x • fderiv ℝ T x) v) :=
    hint.apply_continuousLinearMap v
  have ep : ∀ x, inner ℝ w ((gauss σ (θ i) x • fderiv ℝ T x) v) =
      fderiv ℝ f x v * gauss σ (θ i) x := by
    intro x
    rw [hfv, smul_apply, real_inner_smul_right, real_inner_comm, mul_comm]
  have hI3 : Integrable (fun x => fderiv ℝ f x v * gauss σ (θ i) x) :=
    (hIv.const_inner w).congr (Filter.Eventually.of_forall ep)
  have hN : ‖w‖ ^ 2 = ∫ x, fderiv ℝ f x v * gauss σ (θ i) x := by
    rw [← real_inner_self_eq_norm_sq]
    conv_lhs => rw [hw, hDv, ← hDv, ← hw]
    calc inner ℝ w w = inner ℝ w (∫ x, (gauss σ (θ i) x • fderiv ℝ T x) v) := by rw [← hDv]
      _ = ∫ x, inner ℝ w ((gauss σ (θ i) x • fderiv ℝ T x) v) := (integral_inner hIv w).symm
      _ = _ := integral_congr_ae (Filter.Eventually.of_forall ep)
  have hst := stein hσ (θ i) v hfd hI3 hI1 hI0
  rw [← hN] at hst
  clear_value f w D S
  -- weighted arithmetic-geometric mean inequality
  have hAG : ∫ x, f x * (inner ℝ (x - θ i) v * gauss σ (θ i) x) ≤
      (2 * S)⁻¹ * (σ ^ 2 * S * ‖w‖ ^ 2) + S / 2 * (σ ^ 2 * ‖v‖ ^ 2) := by
    have h1 : ∀ x, f x * (inner ℝ (x - θ i) v * gauss σ (θ i) x) ≤
        (2 * S)⁻¹ * (gauss σ (θ i) x * f x ^ 2) +
          S / 2 * (inner ℝ (x - θ i) v * (inner ℝ (x - θ i) v * gauss σ (θ i) x)) :=
      fun x => amgm hSpos (hg0 x) _ _
    refine (integral_mono hI1 ((hI2.const_mul _).add (hq.const_mul _)) h1).trans ?_
    rw [integral_add' (hI2.const_mul ((2 * S)⁻¹)) (hq.const_mul (S / 2)), integral_const_mul,
      integral_const_mul, moment2 hσ]
    have := mul_le_mul_of_nonneg_left hB2 (by positivity : 0 ≤ (2 * S)⁻¹)
    exact add_le_add this le_rfl
  have hfin : ‖w‖ ^ 2 ≤ S * ‖v‖ ^ 2 := by
    rw [hst] at hAG
    have h1 : (2 * S)⁻¹ * (σ ^ 2 * S * ‖w‖ ^ 2) + S / 2 * (σ ^ 2 * ‖v‖ ^ 2) =
        σ ^ 2 * (‖w‖ ^ 2 / 2 + S * ‖v‖ ^ 2 / 2) := by field_simp
    rw [h1] at hAG
    have := le_of_mul_le_mul_left hAG (by positivity)
    linarith
  calc ‖w‖ = √(‖w‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ √(S * ‖v‖ ^ 2) := Real.sqrt_le_sqrt hfin
    _ = √S * ‖v‖ := by rw [Real.sqrt_mul hSpos.le, Real.sqrt_sq (norm_nonneg _)]
