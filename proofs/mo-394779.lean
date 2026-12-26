import OMAStatements.S_mo_394779
import Mathlib

namespace OMA_H_O
open OMA.S_mo_394779 MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal

section alg
variable {a : ℝ → ℝ} (ha : ∀ x, a x ∈ Icc (0:ℝ) (1/2))
include ha

lemma den_ge (x y : ℝ) : 3/4 ≤ 1 - a x * a y := by
  have h1 := ha x
  have h2 := ha y
  have : a x * a y ≤ (1/2) * (1/2) := mul_le_mul h1.2 h2.2 h2.1 (by norm_num)
  linarith

lemma gain_ge (x y : ℝ) : 1 ≤ gain a x y := by
  have h := den_ge ha x y
  unfold gain
  rw [le_div_iff₀ (by linarith)]
  nlinarith [(ha x).1, (ha y).1, mul_nonneg (ha x).1 (ha y).1]

lemma gain_le (x y : ℝ) : gain a x y ≤ 2 := by
  have h := den_ge ha x y
  unfold gain
  rw [div_le_iff₀ (by linarith)]
  linarith [(ha x).2]

variable (hm : Measurable a) (ν : Measure ℝ) [IsProbabilityMeasure ν]
include hm

lemma int_a : Integrable (fun z : ℝ × ℝ => a z.2) (ν.prod ν) := by
  refine Integrable.of_bound (hm.comp measurable_snd).aestronglyMeasurable (1/2)
    (Filter.Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (ha _).1]
  exact (ha _).2

lemma int_g : Integrable (fun z : ℝ × ℝ => gain a z.1 z.2 * a z.2) (ν.prod ν) := by
  refine Integrable.of_bound (C := 1) ?_ (Filter.Eventually.of_forall fun z => ?_)
  · have h1 : Measurable (fun z : ℝ × ℝ => a z.1) := hm.comp measurable_fst
    have h2 : Measurable (fun z : ℝ × ℝ => a z.2) := hm.comp measurable_snd
    unfold gain
    exact (((h1.const_add 1).div ((h1.mul h2).const_sub 1)).mul h2).aestronglyMeasurable
  · have h1 := gain_ge ha z.1 z.2
    have h2 := gain_le ha z.1 z.2
    have h3 := ha z.2
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by linarith) h3.1)]
    nlinarith [h3.1, h3.2]

lemma ints : 0 ≤ ∫ z : ℝ × ℝ, a z.2 ∂ν.prod ν ∧ (∫ z : ℝ × ℝ, a z.2 ∂ν.prod ν) ≤ 1/2 ∧
    (∫ z : ℝ × ℝ, a z.2 ∂ν.prod ν) ≤ ∫ z : ℝ × ℝ, gain a z.1 z.2 * a z.2 ∂ν.prod ν ∧
    (∫ z : ℝ × ℝ, gain a z.1 z.2 * a z.2 ∂ν.prod ν) ≤ 2 * ∫ z : ℝ × ℝ, a z.2 ∂ν.prod ν := by
  refine ⟨integral_nonneg fun z => (ha _).1, ?_, ?_, ?_⟩
  · calc _ ≤ ∫ z : ℝ × ℝ, (1/2:ℝ) ∂ν.prod ν :=
          integral_mono (int_a ha hm ν) (integrable_const _) fun z => (ha _).2
      _ = 1/2 := by simp
  · refine integral_mono (int_a ha hm ν) (int_g ha hm ν) fun z => ?_
    have h1 := gain_ge ha z.1 z.2
    show a z.2 ≤ gain a z.1 z.2 * a z.2
    nlinarith [(ha z.2).1]
  · rw [← integral_const_mul]
    refine integral_mono (int_g ha hm ν) ((int_a ha hm ν).const_mul 2) fun z => ?_
    exact mul_le_mul_of_nonneg_right (gain_le ha _ _) (ha _).1

lemma scale_b : 3/4 ≤ scale a ν ∧ scale a ν ≤ 1 := by
  obtain ⟨h1, h2, h3, h4⟩ := ints ha hm ν
  unfold scale
  constructor
  · rw [le_div_iff₀ (by linarith)]; linarith
  · rw [div_le_one (by linarith)]; linarith

lemma b_eq : (fun z : ℝ × ℝ => b a ν z.1 z.2 * a z.2) =
    fun z => scale a ν * (gain a z.1 z.2 * a z.2) - a z.2 := by
  funext z; unfold b; ring

lemma mean_eq : meanTerm a ν = 1 - scale a ν := by
  obtain ⟨h1, h2, h3, h4⟩ := ints ha hm ν
  unfold meanTerm
  rw [b_eq ha hm ν, integral_sub ((int_g ha hm ν).const_mul _) (int_a ha hm ν),
    integral_const_mul]
  have : scale a ν * (1 + ∫ z : ℝ × ℝ, gain a z.1 z.2 * a z.2 ∂ν.prod ν) =
      1 + ∫ z : ℝ × ℝ, a z.2 ∂ν.prod ν := by
    unfold scale
    exact div_mul_cancel₀ _ (by linarith)
  linarith

lemma part1 (d : ℝ → ℝ) :
      Integrable (fun z : ℝ × ℝ => b a ν z.1 z.2 * a z.2) (ν.prod ν) ∧
      meanTerm a ν = 1 - scale a ν ∧
      ∀ x y, b a ν x y ∈ Icc (-1/2:ℝ) 2 ∧
        b a ν x y + meanTerm a ν = (1 + b a ν y x) * a x ∧
        σ a d ν x y = (1 + b a ν y x) * d x := by
  refine ⟨?_, mean_eq ha hm ν, fun x y => ⟨?_, ?_, rfl⟩⟩
  · rw [b_eq ha hm ν]
    exact ((int_g ha hm ν).const_mul _).sub (int_a ha hm ν)
  · obtain ⟨h1, h2⟩ := scale_b ha hm ν
    have h3 := gain_ge ha x y
    have h4 := gain_le ha x y
    unfold b
    constructor <;> nlinarith
  · rw [mean_eq ha hm ν]
    have h := den_ge ha x y
    have h' : 1 - a x * a y ≠ 0 := by linarith
    unfold b gain
    rw [mul_comm (a y) (a x)]
    field_simp
    ring
end alg

lemma a0_meas : Measurable a₀ := by
  unfold a₀ A c
  fun_prop

lemma a0_mem (x : ℝ) : a₀ x ∈ Icc (0:ℝ) (1/2) := by
  unfold a₀ A c
  have h1 : exp (-(max x 0)) ≤ 1 := by
    rw [Real.exp_le_one_iff]; linarith [le_max_right x 0]
  have h2 := exp_pos (-(max x 0))
  constructor
  · have := mul_nonneg (sub_nonneg.2 h1) h2.le
    linarith
  · nlinarith

lemma f_pos (y : ℝ) : 0 < f y := log_pos (by linarith [exp_pos y])

lemma exp_nf (y : ℝ) : exp (-f y) = (1 + exp y)⁻¹ := by
  unfold f
  rw [Real.exp_neg, exp_log (by positivity)]

lemma c_f (y : ℝ) : c (f y) = exp y / (1 + exp y) := by
  unfold c
  rw [exp_nf]
  have : 1 + exp y ≠ 0 := by positivity
  field_simp
  ring

lemma f_deriv (y : ℝ) : HasDerivAt f (c (f y)) y := by
  rw [c_f]
  exact ((Real.hasDerivAt_exp y).const_add 1).log (by positivity)

lemma f_deriv2 (y : ℝ) : HasDerivAt (deriv f) (2 * a₀ (f y)) y := by
  have h : deriv f = fun y => exp y / (1 + exp y) := by
    funext y; rw [(f_deriv y).deriv, c_f]
  have hp : 1 + exp y ≠ 0 := by positivity
  rw [h]
  refine HasDerivAt.congr_deriv ((Real.hasDerivAt_exp y).div ((Real.hasDerivAt_exp y).const_add 1) hp) ?_
  unfold a₀ A
  rw [max_eq_left (f_pos y).le, c_f, exp_nf]
  field_simp
  ring

lemma c_mem (y : ℝ) : c (f y) ∈ Ioo (0:ℝ) 1 := by
  have := exp_pos y
  rw [c_f]
  exact ⟨by positivity, by rw [div_lt_one (by positivity)]; linarith⟩

lemma f_meas : Measurable f := by unfold f; fun_prop

lemma g_f (y : ℝ) : g (f y) = y := by
  unfold g f
  rw [exp_log (by positivity), add_sub_cancel_left, log_exp]

lemma f_g {x : ℝ} (hx : 0 < x) : f (g x) = x := by
  unfold g f
  rw [exp_log (by linarith [Real.add_one_lt_exp hx.ne']), add_sub_cancel, log_exp]

lemma density {t : ℝ} (ht : 0 < t) :
    μ t = volume.withDensity (fun x => ENNReal.ofReal (p t x)) := by
  have hv : t.toNNReal ≠ 0 := by simpa using ht
  ext B hB
  have him : f '' (f ⁻¹' B) = B ∩ Ioi 0 := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩; exact ⟨hy, f_pos y⟩
    · rintro ⟨h1, h2⟩
      exact ⟨g x, by simpa [f_g h2] using h1, f_g h2⟩
  have hinj : InjOn f (f ⁻¹' B) := fun x _ y _ h => by rw [← g_f x, h, g_f]
  unfold μ
  rw [Measure.map_apply f_meas hB, gaussianReal_apply _ hv, withDensity_apply _ hB]
  have h0 : ∫⁻ x in B, ENNReal.ofReal (p t x) = ∫⁻ x in B ∩ Ioi 0, ENNReal.ofReal (p t x) := by
    rw [inter_comm, ← setLIntegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun x => ?_
    by_cases hx : 0 < x
    · rw [indicator_of_mem (mem_Ioi.2 hx)]
    · rw [indicator_of_notMem (by simpa using hx)]
      simp [p, hx]
  rw [h0, ← him, lintegral_image_eq_lintegral_abs_deriv_mul (f_meas hB)
    (fun x _ => (f_deriv x).hasDerivWithinAt) hinj]
  refine lintegral_congr fun y => ?_
  have hc := (c_mem y).1
  rw [← ENNReal.ofReal_mul (abs_nonneg _), abs_of_pos hc]
  unfold p
  rw [if_pos (f_pos y), g_f, mul_div_cancel₀ _ hc.ne']
  rfl

lemma heat_eq {t : ℝ} (ht : 0 < t) (y : ℝ) :
    heat t y = (√(2 * π * t))⁻¹ * exp (-y ^ 2 / (2 * t)) := by
  unfold heat gaussianPDFReal
  rw [Real.coe_toNNReal _ ht.le, sub_zero]

lemma heat_y {t : ℝ} (ht : 0 < t) (y : ℝ) : HasDerivAt (heat t) (-y / t * heat t y) y := by
  have h : heat t = fun y => (√(2 * π * t))⁻¹ * exp (-y ^ 2 / (2 * t)) := funext (heat_eq ht)
  rw [h]
  refine HasDerivAt.congr_deriv (((((hasDerivAt_id y).pow 2).neg.div_const (2 * t)).exp.const_mul (√(2 * π * t))⁻¹)) ?_
  simp only [id, Pi.neg_apply, Pi.pow_apply, mul_one]
  field_simp
  norm_num

lemma heat_yy {t : ℝ} (ht : 0 < t) (y : ℝ) :
    HasDerivAt (fun y => -y / t * heat t y) ((y ^ 2 / t ^ 2 - 1 / t) * heat t y) y := by
  refine HasDerivAt.congr_deriv ((((hasDerivAt_id y).neg.div_const t).mul (heat_y ht y))) ?_
  simp only [id, Pi.neg_apply, Pi.pow_apply, mul_one]
  field_simp
  ring

lemma heat_t {t : ℝ} (ht : 0 < t) (y : ℝ) :
    HasDerivAt (fun s => heat s y) ((y ^ 2 / t ^ 2 - 1 / t) * heat t y / 2) t := by
  have hpos : 0 < 2 * π * t := by positivity
  have hs : √(2 * π * t) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
  have h1 : HasDerivAt (fun s => 2 * π * s) (2 * π) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * π)
  have h2 := (h1.sqrt hpos.ne').inv hs
  have h3 : HasDerivAt (fun s : ℝ => -y ^ 2 / (2 * s)) (y ^ 2 / (2 * t ^ 2)) t := by
    have h4 : HasDerivAt (fun s : ℝ => 2 * s) 2 t := by
      simpa using (hasDerivAt_id t).const_mul (2:ℝ)
    refine HasDerivAt.congr_deriv ((hasDerivAt_const t (-y ^ 2)).div h4 (by positivity)) ?_
    field_simp
    ring
  have h5 := h2.mul h3.exp
  have h6 : HasDerivAt (fun s => heat s y) _ t := h5.congr_of_eventuallyEq (by
    filter_upwards [lt_mem_nhds ht] with s hs
    exact heat_eq hs y)
  refine HasDerivAt.congr_deriv (h6) ?_
  rw [heat_eq ht]
  have hq : √(2 * π * t) ^ 2 = 2 * π * t := Real.sq_sqrt hpos.le
  simp only [Pi.inv_apply]
  rw [hq]
  field_simp
  ring

lemma c_pos {x : ℝ} (hx : 0 < x) : 0 < c x := by
  have := c_mem (g x)
  rw [f_g hx] at this
  exact this.1

lemma g_deriv {x : ℝ} (hx : 0 < x) : HasDerivAt g (1 / c x) x := by
  have h : 0 < exp x - 1 := by linarith [Real.add_one_lt_exp hx.ne']
  refine HasDerivAt.congr_deriv (((Real.hasDerivAt_exp x).sub_const 1).log h.ne') ?_
  have hc := (c_pos hx).ne'
  unfold c at *
  rw [div_eq_div_iff h.ne' hc, mul_sub, ← Real.exp_add]
  simp

lemma pde {t : ℝ} (ht : 0 < t) {x : ℝ} (hx : 0 < x) : HasDerivAt (fun s => p s x)
        (deriv (fun y => c y * deriv (fun z => c z * p t z) y) x / 2) t := by
  have e1 : ∀ y, 0 < y → (fun z => c z * p t z) =ᶠ[nhds y] fun z => heat t (g z) := by
    intro y hy
    filter_upwards [lt_mem_nhds hy] with z hz
    unfold p
    rw [if_pos hz, mul_div_cancel₀ _ (c_pos hz).ne']
  have e2 : (fun y => c y * deriv (fun z => c z * p t z) y) =ᶠ[nhds x]
      fun y => -(g y) / t * heat t (g y) := by
    filter_upwards [lt_mem_nhds hx] with y hy
    have e := ((heat_y ht (g y)).comp y (g_deriv hy)).deriv
    rw [(e1 y hy).deriv_eq]
    refine (congrArg (c y * ·) e).trans ?_
    have := (c_pos hy).ne'
    field_simp
  have e3 := ((heat_yy ht (g x)).comp x (g_deriv hx)).deriv
  rw [e2.deriv_eq]
  have e4 : (fun s => p s x) = fun s => heat s (g x) / c x := by
    funext s; unfold p; rw [if_pos hx]
  rw [e4]
  refine HasDerivAt.congr_deriv ((heat_t ht (g x)).div_const (c x)) ?_
  refine Eq.trans ?_ (congrArg (· / 2) e3).symm
  ring

end OMA_H_O

open OMA_H_O OMA.S_mo_394779 in
theorem OMA.solution : type_of% @OMA.S_mo_394779.main := by
  refine ⟨fun a d ha hm ν _ => part1 ha hm ν d, a0_meas, a0_mem,
    fun y => ⟨f_pos y, c_mem y, f_deriv y, f_deriv2 y⟩, fun t => ?_,
    fun t ht => ⟨density ht, fun x hx => pde ht hx⟩⟩
  have hP : MeasureTheory.IsProbabilityMeasure (μ t) :=
    MeasureTheory.Measure.isProbabilityMeasure_map f_meas.aemeasurable
  refine ⟨hP, fun y z => ⟨?_, ?_⟩⟩
  · rw [(f_deriv2 y).deriv, mul_div_cancel_left₀ _ two_ne_zero]
    exact (((part1 a0_mem a0_meas (μ t) c).2.2 (f y) (f z)).2).1
  · rw [(f_deriv y).deriv]
    rfl
