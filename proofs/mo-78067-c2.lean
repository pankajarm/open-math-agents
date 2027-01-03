import OMAStatements.S_mo_78067_c2
import Mathlib

/-
Corrected edition of mo-78067 (https://mathoverflow.net/questions/78067),
proving L¹ decay of the Fourier transform of the truncated Gaussian together
with sharp super-exponential upper and lower bounds and the exact decay rate
lim_{k → ∞} 4^{-k} log ‖Ĝ_k‖_{L¹} = -a².

Credit: @pankajarm; extending @ChaloupeMusic (parent statement PR 114337) and
@Kay0k1 (first and current proof on main, PR 170872, whose derivative and
Fourier L¹-bound helpers are adapted below).
-/

namespace OMA.Aux_mo_78067_c2

open OMA.S_mo_78067_c2
open MeasureTheory Filter Set
open scoped FourierTransform ContDiff Topology Real

private noncomputable def scale (k : ℕ) : ℝ := ((1 : ℝ) / 2) ^ k

private noncomputable def gauss (x : ℝ) : ℝ := Real.exp (-x ^ 2)

private noncomputable def f₀ (φ : ℝ → ℝ) (a : ℝ) (x : ℝ) : ℝ := φ (a * x) * gauss x

private noncomputable def f₁ (φ : ℝ → ℝ) (a : ℝ) (x : ℝ) : ℝ :=
  (a * deriv φ (a * x) - 2 * x * φ (a * x)) * gauss x

private noncomputable def f₂ (φ : ℝ → ℝ) (a : ℝ) (x : ℝ) : ℝ :=
  (a ^ 2 * deriv (deriv φ) (a * x) - 4 * x * (a * deriv φ (a * x)) +
    (4 * x ^ 2 - 2) * φ (a * x)) * gauss x

private noncomputable def complexify (f : ℝ → ℝ) (x : ℝ) : ℂ := f x

private lemma scale_le (k : ℕ) : 0 ≤ scale k ∧ scale k ≤ 1 :=
  ⟨by unfold scale; positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩

private lemma trunc_eq (φ : ℝ → ℝ) (k : ℕ) :
    truncGauss φ k = complexify (f₀ φ (scale k)) := by
  funext x
  simp [truncGauss, f₀, gauss, complexify, scale, zpow_neg, zpow_natCast, one_div]

private lemma gauss_deriv (x : ℝ) : HasDerivAt gauss (-2 * x * gauss x) x := by
  have hh := (((hasDerivAt_id x).pow 2).neg).exp
  convert hh using 1 <;> first | rfl | (simp [gauss]; ring)

private lemma derivs (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (a x : ℝ) :
    HasDerivAt (f₀ φ a) (f₁ φ a x) x ∧ HasDerivAt (f₁ φ a) (f₂ φ a x) x := by
  have hψ : ContDiff ℝ ∞ (deriv φ) := ContDiff.deriv' (by simpa using hφ)
  have hc := (hasDerivAt_id x).const_mul a
  have h0 := ((hφ.differentiable (by simp) (a * x)).hasDerivAt).comp x hc
  have h1 := ((hψ.differentiable (by simp) (a * x)).hasDerivAt).comp x hc
  have h2 := ((hasDerivAt_id x).const_mul 2).mul h0
  constructor
  · have hh := h0.mul (gauss_deriv x)
    convert hh using 1 <;> first | rfl | (simp [f₁]; ring)
  · have hh := ((h1.const_mul a).sub h2).mul (gauss_deriv x)
    convert hh using 1 <;> first | rfl | (simp [f₂]; ring)

private lemma compact_bound (f : ℝ → ℝ) (hf : Continuous f) (hc : HasCompactSupport f) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x, |f x| ≤ B := by
  obtain ⟨B, hB⟩ := hc.exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max 0 B, le_max_left _ _, ?_⟩
  intro x
  by_cases hx : x ∈ tsupport f
  · exact (by simpa only [Real.norm_eq_abs] using hB x hx : |f x| ≤ B).trans (le_max_right _ _)
  · rw [image_eq_zero_of_notMem_tsupport hx, abs_zero]
    exact le_max_left _ _

private noncomputable def major (B x : ℝ) : ℝ := (10 * B) * (1 + x ^ 2) * gauss x

private lemma major_int (B : ℝ) : Integrable (major B) := by
  have h₀ : Integrable gauss := by
    unfold gauss
    simpa using integrable_exp_neg_mul_sq (show (0 : ℝ) < 1 by norm_num)
  have h₂ : Integrable (fun x : ℝ => x ^ 2 * gauss x) := by
    simpa [gauss, Real.rpow_two] using
      integrable_rpow_mul_exp_neg_mul_sq (b := 1) (s := 2) (by norm_num) (by norm_num)
  have hs := (h₀.add h₂).const_mul (10 * B)
  convert hs using 1
  funext x
  unfold major
  dsimp
  ring

private lemma all_bounded (φ : ℝ → ℝ) (a B : ℝ) (ha : 0 ≤ a) (ha₁ : a ≤ 1)
    (hB : 0 ≤ B) (h₀ : ∀ x, |φ x| ≤ B) (h₁ : ∀ x, |deriv φ x| ≤ B)
    (h₂ : ∀ x, |deriv (deriv φ) x| ≤ B) (x : ℝ) :
    |f₀ φ a x| ≤ major B x ∧ |f₁ φ a x| ≤ major B x ∧ |f₂ φ a x| ≤ major B x := by
  have hg : 0 ≤ gauss x := Real.exp_nonneg _
  have hx : |x| ≤ 1 + x ^ 2 := by
    have hs := sq_nonneg (|x| - 1)
    rw [sub_sq, sq_abs] at hs
    linarith [sq_nonneg x]
  have hzero := h₀ (a * x)
  have hone : |a * deriv φ (a * x)| ≤ B := by
    rw [abs_mul, abs_of_nonneg ha]
    have hb := mul_le_mul ha₁ (h₁ (a * x)) (abs_nonneg _) zero_le_one
    simpa using hb
  have htwo : |a ^ 2 * deriv (deriv φ) (a * x)| ≤ B := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    have hb := mul_le_mul (pow_le_one₀ (n := 2) ha ha₁) (h₂ (a * x)) (abs_nonneg _) zero_le_one
    simpa using hb
  have hquad : |4 * x ^ 2 - 2| ≤ 4 * x ^ 2 + 2 := by
    apply abs_le.mpr
    constructor <;> nlinarith
  have hBx := mul_le_mul_of_nonneg_right hx hB
  have hBsq : 0 ≤ B * x ^ 2 := mul_nonneg hB (sq_nonneg x)
  have hp₀ : |φ (a * x)| ≤ (10 * B) * (1 + x ^ 2) := by nlinarith only [hzero, hB, hBsq]
  have hp₁ : |a * deriv φ (a * x) - 2 * x * φ (a * x)| ≤ (10 * B) * (1 + x ^ 2) := by
    calc
      _ ≤ |a * deriv φ (a * x)| + |2 * x * φ (a * x)| := abs_sub _ _
      _ ≤ B + 2 * |x| * B := by
        rw [abs_mul (2 * x), abs_mul (2 : ℝ), abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        exact add_le_add hone (mul_le_mul_of_nonneg_left hzero (by positivity))
      _ ≤ _ := by nlinarith only [hBx, hB, hBsq]
  have hp₂ :
      |a ^ 2 * deriv (deriv φ) (a * x) - 4 * x * (a * deriv φ (a * x)) + (4 * x ^ 2 - 2) * φ (a * x)|
        ≤ (10 * B) * (1 + x ^ 2) := by
    calc
      _ ≤ |a ^ 2 * deriv (deriv φ) (a * x) - 4 * x * (a * deriv φ (a * x))| +
          |(4 * x ^ 2 - 2) * φ (a * x)| := abs_add_le _ _
      _ ≤ (|a ^ 2 * deriv (deriv φ) (a * x)| + |4 * x * (a * deriv φ (a * x))|) +
          |(4 * x ^ 2 - 2) * φ (a * x)| := add_le_add (abs_sub _ _) le_rfl
      _ ≤ (B + 4 * |x| * B) + (4 * x ^ 2 + 2) * B := by
        rw [abs_mul (4 * x), abs_mul (4 : ℝ), abs_mul (4 * x ^ 2 - 2),
          abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
        exact add_le_add (add_le_add htwo (mul_le_mul_of_nonneg_left hone (by positivity)))
          (mul_le_mul hquad hzero (abs_nonneg _) (by positivity))
      _ ≤ _ := by nlinarith only [hBx, hB, hBsq]
  refine ⟨?_, ?_, ?_⟩
  · rw [f₀, abs_mul, abs_of_nonneg hg, major]
    exact mul_le_mul_of_nonneg_right hp₀ hg
  · rw [f₁, abs_mul, abs_of_nonneg hg, major]
    exact mul_le_mul_of_nonneg_right hp₁ hg
  · rw [f₂, abs_mul, abs_of_nonneg hg, major]
    exact mul_le_mul_of_nonneg_right hp₂ hg

private lemma eventually_zero (φ : ℝ → ℝ)
    (hs : tsupport φ ⊆ {x : ℝ | 1 / 2 < |x| ∧ |x| ≤ 2}) (x : ℝ) :
    ∀ᶠ k : ℕ in atTop, f₀ φ (scale k) x = 0 ∧ f₂ φ (scale k) x = 0 := by
  have hpow : Tendsto scale atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hx : Tendsto (fun k => scale k * x) atTop (𝓝 0) := by
    simpa using hpow.mul_const x
  have habs : Tendsto (fun k => |scale k * x|) atTop (𝓝 0) := by simpa using hx.abs
  have hlt : ∀ᶠ k in atTop, |scale k * x| < 1 / 2 :=
    habs.eventually (Iio_mem_nhds (by norm_num))
  filter_upwards [hlt] with k hk
  let z := scale k * x
  have hφ : z ∉ tsupport φ := fun h => (not_lt_of_ge hk.le) (hs h).1
  have hφ' : z ∉ tsupport (deriv φ) := fun h => hφ (tsupport_deriv_subset h)
  have hz₀ : φ z = 0 := image_eq_zero_of_notMem_tsupport hφ
  have hz₁ : deriv φ z = 0 := deriv_of_notMem_tsupport hφ
  have hz₂ : deriv (deriv φ) z = 0 := deriv_of_notMem_tsupport hφ'
  change φ z * gauss x = 0 ∧
    ((scale k) ^ 2 * deriv (deriv φ) z - 4 * x * (scale k * deriv φ z) +
      (4 * x ^ 2 - 2) * φ z) * gauss x = 0
  simp [hz₀, hz₁, hz₂]

private lemma norm_fourier_le (g : ℝ → ℂ) (x : ℝ) : ‖𝓕 g x‖ ≤ ∫ y, ‖g y‖ := by
  rw [Real.fourier_eq]
  exact (norm_integral_le_integral_norm _).trans_eq (by simp_rw [Circle.norm_smul])

private lemma frequency_bound (f : ℝ → ℂ) (hf : Integrable f) (hf₁ : Integrable (deriv f))
    (hf₂ : Integrable (deriv (deriv f))) (hd₁ : Differentiable ℝ f)
    (hd₂ : Differentiable ℝ (deriv f)) (x : ℝ) :
    x ^ 2 * ‖𝓕 f x‖ ≤ (∫ y, ‖deriv (deriv f) y‖) / (2 * Real.pi) ^ 2 := by
  let c : ℂ := 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)
  have hc : ‖c‖ = 2 * Real.pi * |x| := by
    simp [c, Complex.norm_real, abs_of_nonneg Real.pi_pos.le]
  have h₁ : 𝓕 (deriv f) x = c • 𝓕 f x := congrFun (Real.fourier_deriv hf hd₁ hf₁) x
  have h₂ : 𝓕 (deriv (deriv f)) x = c • 𝓕 (deriv f) x :=
    congrFun (Real.fourier_deriv hf₁ hd₂ hf₂) x
  have H := norm_fourier_le (deriv (deriv f)) x
  rw [h₂, h₁, norm_smul, norm_smul, hc] at H
  apply (le_div_iff₀ (by positivity : 0 < (2 * Real.pi) ^ 2)).2
  calc
    _ = |x| ^ 2 * ‖𝓕 f x‖ * (2 * Real.pi) ^ 2 := by rw [sq_abs]
    _ = (2 * Real.pi * |x|) * ((2 * Real.pi * |x|) * ‖𝓕 f x‖) := by ring
    _ ≤ _ := H

private lemma fourierBound (f : ℝ → ℂ) (hf : Integrable f) (hf₁ : Integrable (deriv f))
    (hf₂ : Integrable (deriv (deriv f))) (hd₁ : Differentiable ℝ f)
    (hd₂ : Differentiable ℝ (deriv f)) :
    eLpNorm (𝓕 f) 1 volume ≤ ENNReal.ofReal
      (((∫ x, ‖f x‖) + (∫ x, ‖deriv (deriv f) x‖) / (2 * Real.pi) ^ 2) *
        ∫ x : ℝ, (1 + x ^ 2)⁻¹) := by
  let A := ∫ x, ‖f x‖
  let B := (∫ x, ‖deriv (deriv f) x‖) / (2 * Real.pi) ^ 2
  have hA : 0 ≤ A := integral_nonneg (fun _ => norm_nonneg _)
  have hB : 0 ≤ B := div_nonneg (integral_nonneg (fun _ => norm_nonneg _)) (sq_nonneg _)
  have hpoint (x : ℝ) : ‖𝓕 f x‖ ≤ (A + B) * (1 + x ^ 2)⁻¹ := by
    rw [← div_eq_mul_inv]
    apply (le_div_iff₀ (by positivity)).2
    have h := add_le_add (norm_fourier_le f x) (frequency_bound f hf hf₁ hf₂ hd₁ hd₂ x)
    dsimp [A] at h ⊢
    linarith only [h]
  rw [eLpNorm_one_eq_lintegral_enorm]
  calc
    _ ≤ ∫⁻ x : ℝ, ENNReal.ofReal ((A + B) * (1 + x ^ 2)⁻¹) := by
      apply lintegral_mono
      intro x
      simpa only [ofReal_norm] using ENNReal.ofReal_le_ofReal (hpoint x)
    _ = _ := by
      rw [← ofReal_integral_eq_lintegral_ofReal (integrable_inv_one_add_sq.const_mul (A + B))
        (Eventually.of_forall (fun x => mul_nonneg (add_nonneg hA hB) (by positivity))),
        integral_const_mul]

private lemma parent_decay (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ {x : ℝ | 1 / 2 < |x| ∧ |x| ≤ 2}) (hφrange : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1) :
    Tendsto (fun k : ℕ => eLpNorm (𝓕 (truncGauss φ k)) 1 volume) atTop (𝓝 0) := by
  have h₁ : ContDiff ℝ ∞ (deriv φ) := ContDiff.deriv' (by simpa using hφ)
  have h₂ : ContDiff ℝ ∞ (deriv (deriv φ)) := ContDiff.deriv' (by simpa using h₁)
  obtain ⟨C₁, hC₁, hbound₁⟩ := compact_bound _ h₁.continuous hc.deriv
  obtain ⟨C₂, hC₂, hbound₂⟩ := compact_bound _ h₂.continuous hc.deriv.deriv
  let B := 1 + C₁ + C₂
  have hB : 0 ≤ B := by dsimp [B]; linarith
  have hm := major_int B
  have hm₀ (k x) := all_bounded φ (scale k) B (scale_le k).1 (scale_le k).2 hB
      (fun z => by rw [abs_of_nonneg (hφrange z).1]; dsimp [B]; linarith [(hφrange z).2])
      (fun z => by dsimp [B]; linarith [hbound₁ z])
      (fun z => by dsimp [B]; linarith [hbound₂ z]) x
  let U₀ k := complexify (f₀ φ (scale k))
  let U₁ k := complexify (f₁ φ (scale k))
  let U₂ k := complexify (f₂ φ (scale k))
  have hD₀ (k x) : HasDerivAt (U₀ k) (U₁ k x) x := (derivs φ hφ (scale k) x).1.ofReal_comp
  have hD₁ (k x) : HasDerivAt (U₁ k) (U₂ k x) x := (derivs φ hφ (scale k) x).2.ofReal_comp
  have hD₀eq (k) : deriv (U₀ k) = U₁ k := funext (fun x => (hD₀ k x).deriv)
  have hD₁eq (k) : deriv (U₁ k) = U₂ k := funext (fun x => (hD₁ k x).deriv)
  have hC₀ (k) : Continuous (U₀ k) :=
    continuous_iff_continuousAt.mpr (fun x => (hD₀ k x).continuousAt)
  have hC₁' (k) : Continuous (U₁ k) :=
    continuous_iff_continuousAt.mpr (fun x => (hD₁ k x).continuousAt)
  have hC₂' (k) : Continuous (U₂ k) := by
    change Continuous (fun x : ℝ => ((f₂ φ (scale k) x : ℝ) : ℂ))
    refine Complex.continuous_ofReal.comp ?_
    unfold f₂ gauss
    have hc' : Continuous (fun x : ℝ => scale k * x) := continuous_const.mul continuous_id
    exact ((((h₂.continuous.comp hc').const_mul ((scale k) ^ 2)).sub
      ((continuous_id.const_mul 4).mul ((h₁.continuous.comp hc').const_mul (scale k)))).add
      ((((continuous_id.pow 2).const_mul 4).sub continuous_const).mul
        (hφ.continuous.comp hc'))).mul ((continuous_id.pow 2).neg.rexp)
  have hM₀ (k x) : ‖U₀ k x‖ ≤ major B x := by
    simpa [U₀, complexify, Complex.norm_real, Real.norm_eq_abs] using (hm₀ k x).1
  have hM₁ (k x) : ‖U₁ k x‖ ≤ major B x := by
    simpa [U₁, complexify, Complex.norm_real, Real.norm_eq_abs] using (hm₀ k x).2.1
  have hM₂ (k x) : ‖U₂ k x‖ ≤ major B x := by
    simpa [U₂, complexify, Complex.norm_real, Real.norm_eq_abs] using (hm₀ k x).2.2
  have hI₀ (k) : Integrable (U₀ k) :=
    hm.mono' (hC₀ k).aestronglyMeasurable (Eventually.of_forall (hM₀ k))
  have hI₁ (k) : Integrable (U₁ k) :=
    hm.mono' (hC₁' k).aestronglyMeasurable (Eventually.of_forall (hM₁ k))
  have hI₂ (k) : Integrable (U₂ k) :=
    hm.mono' (hC₂' k).aestronglyMeasurable (Eventually.of_forall (hM₂ k))
  have hdct (U : ℕ → ℝ → ℂ) (hcU : ∀ k, Continuous (U k))
      (hbU : ∀ k x, ‖U k x‖ ≤ major B x) (hzU : ∀ x, ∀ᶠ k in atTop, U k x = 0) :
      Tendsto (fun k => ∫ x, ‖U k x‖) atTop (𝓝 0) := by
    have hh := tendsto_integral_filter_of_dominated_convergence (μ := volume)
      (F := fun k x => ‖U k x‖) (f := fun _ => 0) (major B)
      (Eventually.of_forall (fun k => (hcU k).norm.aestronglyMeasurable))
      (Eventually.of_forall (fun k => Eventually.of_forall (fun x => by
        simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hbU k x))) hm
      (Eventually.of_forall (fun x => tendsto_const_nhds.congr' ((hzU x).mono
        (fun k hk => by simp [hk]))))
    simpa using hh
  have hL₀ := hdct U₀ hC₀ hM₀ (fun x => (eventually_zero φ hs x).mono
    (fun k hk => by simp [U₀, complexify, hk.1]))
  have hL₂ := hdct U₂ hC₂' hM₂ (fun x => (eventually_zero φ hs x).mono
    (fun k hk => by simp [U₂, complexify, hk.2]))
  let bound (k : ℕ) := ((∫ x, ‖U₀ k x‖) + (∫ x, ‖U₂ k x‖) / (2 * Real.pi) ^ 2) *
    ∫ x : ℝ, (1 + x ^ 2)⁻¹
  have ht : Tendsto bound atTop (𝓝 0) := by
    simpa only [bound, zero_div, add_zero, zero_mul] using
      ((hL₀.add (hL₂.div_const ((2 * Real.pi) ^ 2))).mul_const (∫ x : ℝ, (1 + x ^ 2)⁻¹))
  have ht' : Tendsto (fun k => ENNReal.ofReal (bound k)) atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero, Function.comp_def] using
      (ENNReal.continuous_ofReal.tendsto 0).comp ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht'
  · intro k
    exact bot_le
  · intro k
    change eLpNorm (𝓕 (truncGauss φ k)) 1 volume ≤ ENNReal.ofReal (bound k)
    rw [trunc_eq]
    change eLpNorm (𝓕 (U₀ k)) 1 volume ≤ _
    have hb := fourierBound (U₀ k) (hI₀ k) (by rw [hD₀eq]; exact hI₁ k)
      (by rw [hD₀eq, hD₁eq]; exact hI₂ k)
      (fun x => (hD₀ k x).differentiableAt)
      (by rw [hD₀eq]; exact fun x => (hD₁ k x).differentiableAt)
    rwa [hD₀eq, hD₁eq] at hb

private lemma innerRadius_props (φ : ℝ → ℝ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ {x : ℝ | 1 / 2 < |x| ∧ |x| ≤ 2}) (hne : ∃ x₀, φ x₀ ≠ 0) :
    let a := innerRadius φ
    (1 / 2 < a ∧ a ≤ 2) ∧ (∀ x ∈ tsupport φ, a ≤ |x|) := by
  set S := {r : ℝ | ∃ x : ℝ, φ x ≠ 0 ∧ r = |x|}
  obtain ⟨x₀, hx₀⟩ := hne
  have hS_ne : S.Nonempty := ⟨|x₀|, x₀, hx₀, rfl⟩
  have hts_ne : (tsupport φ).Nonempty := ⟨x₀, subset_tsupport φ hx₀⟩
  have hS_bdd : BddBelow S := ⟨0, by rintro _ ⟨x, _, rfl⟩; exact abs_nonneg x⟩
  have ha_le_ts : ∀ x ∈ tsupport φ, innerRadius φ ≤ |x| := by
    intro x hx
    have hclosed : IsClosed {y : ℝ | innerRadius φ ≤ |y|} :=
      isClosed_le continuous_const continuous_abs
    have hsub : Function.support φ ⊆ {y : ℝ | innerRadius φ ≤ |y|} := by
      intro y hy
      exact csInf_le hS_bdd ⟨y, hy, rfl⟩
    exact closure_minimal hsub hclosed hx
  obtain ⟨xmin, hxmin_mem, hxmin_min⟩ :=
    hc.isCompact.exists_isMinOn hts_ne continuous_abs.continuousOn
  have hmin_le_a : |xmin| ≤ innerRadius φ := by
    refine le_csInf hS_ne ?_
    rintro _ ⟨x, hx, rfl⟩
    exact hxmin_min (subset_tsupport φ hx)
  have hxmin_gt : 1 / 2 < |xmin| := (hs hxmin_mem).1
  have ha_le_2 : innerRadius φ ≤ 2 :=
    (csInf_le hS_bdd ⟨x₀, hx₀, rfl⟩).trans (hs (subset_tsupport φ hx₀)).2
  exact ⟨⟨lt_of_lt_of_le hxmin_gt hmin_le_a, ha_le_2⟩, ha_le_ts⟩

private lemma sharp_rate_proof (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ {x : ℝ | 1 / 2 < |x| ∧ |x| ≤ 2}) (hφrange : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1)
    (hne : ∃ x₀, φ x₀ ≠ 0) :
    let a := innerRadius φ
    (1 / 2 < a ∧ a ≤ 2) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ k : ℕ,
      eLpNorm (𝓕 (truncGauss φ k)) 1 volume ≤
        ENNReal.ofReal (C * (8 : ℝ) ^ k * Real.exp (-a ^ 2 * (4 : ℝ) ^ k))) ∧
    (∀ x₀ : ℝ, φ x₀ ≠ 0 → ∀ k : ℕ,
      ENNReal.ofReal (φ x₀ * Real.exp (-x₀ ^ 2 * (4 : ℝ) ^ k)) ≤
        eLpNorm (𝓕 (truncGauss φ k)) 1 volume) ∧
    Tendsto (fun k : ℕ =>
      Real.log (eLpNorm (𝓕 (truncGauss φ k)) 1 volume).toReal / (4 : ℝ) ^ k)
      atTop (𝓝 (-a ^ 2)) := by
  set a := innerRadius φ
  obtain ⟨⟨ha_gt, ha_le⟩, ha_ts⟩ := innerRadius_props φ hc hs hne
  have ha_pos : 0 < a := by linarith
  have h₁ : ContDiff ℝ ∞ (deriv φ) := ContDiff.deriv' (by simpa using hφ)
  have h₂ : ContDiff ℝ ∞ (deriv (deriv φ)) := ContDiff.deriv' (by simpa using h₁)
  obtain ⟨C₁, hC₁, hbound₁⟩ := compact_bound _ h₁.continuous hc.deriv
  obtain ⟨C₂, hC₂, hbound₂⟩ := compact_bound _ h₂.continuous hc.deriv.deriv
  let B := 1 + C₁ + C₂
  have hB : 0 < B := by dsimp [B]; linarith
  have hm := major_int B
  have hm₀ (k x) := all_bounded φ (scale k) B (scale_le k).1 (scale_le k).2 hB.le
      (fun z => by rw [abs_of_nonneg (hφrange z).1]; dsimp [B]; linarith [(hφrange z).2])
      (fun z => by dsimp [B]; linarith [hbound₁ z])
      (fun z => by dsimp [B]; linarith [hbound₂ z]) x
  let U₀ k := complexify (f₀ φ (scale k))
  let U₁ k := complexify (f₁ φ (scale k))
  let U₂ k := complexify (f₂ φ (scale k))
  have hD₀ (k x) : HasDerivAt (U₀ k) (U₁ k x) x := (derivs φ hφ (scale k) x).1.ofReal_comp
  have hD₁ (k x) : HasDerivAt (U₁ k) (U₂ k x) x := (derivs φ hφ (scale k) x).2.ofReal_comp
  have hD₀eq (k) : deriv (U₀ k) = U₁ k := funext (fun x => (hD₀ k x).deriv)
  have hD₁eq (k) : deriv (U₁ k) = U₂ k := funext (fun x => (hD₁ k x).deriv)
  have hC₀ (k) : Continuous (U₀ k) :=
    continuous_iff_continuousAt.mpr (fun x => (hD₀ k x).continuousAt)
  have hC₁' (k) : Continuous (U₁ k) :=
    continuous_iff_continuousAt.mpr (fun x => (hD₁ k x).continuousAt)
  have hC₂' (k) : Continuous (U₂ k) := by
    change Continuous (fun x : ℝ => ((f₂ φ (scale k) x : ℝ) : ℂ))
    refine Complex.continuous_ofReal.comp ?_
    unfold f₂ gauss
    have hc' : Continuous (fun x : ℝ => scale k * x) := continuous_const.mul continuous_id
    exact ((((h₂.continuous.comp hc').const_mul ((scale k) ^ 2)).sub
      ((continuous_id.const_mul 4).mul ((h₁.continuous.comp hc').const_mul (scale k)))).add
      ((((continuous_id.pow 2).const_mul 4).sub continuous_const).mul
        (hφ.continuous.comp hc'))).mul ((continuous_id.pow 2).neg.rexp)
  have hM₀ (k x) : ‖U₀ k x‖ ≤ major B x := by
    simpa [U₀, complexify, Complex.norm_real, Real.norm_eq_abs] using (hm₀ k x).1
  have hM₁ (k x) : ‖U₁ k x‖ ≤ major B x := by
    simpa [U₁, complexify, Complex.norm_real, Real.norm_eq_abs] using (hm₀ k x).2.1
  have hM₂ (k x) : ‖U₂ k x‖ ≤ major B x := by
    simpa [U₂, complexify, Complex.norm_real, Real.norm_eq_abs] using (hm₀ k x).2.2
  have hI₀ (k) : Integrable (U₀ k) :=
    hm.mono' (hC₀ k).aestronglyMeasurable (Eventually.of_forall (hM₀ k))
  have hI₁ (k) : Integrable (U₁ k) :=
    hm.mono' (hC₁' k).aestronglyMeasurable (Eventually.of_forall (hM₁ k))
  have hI₂ (k) : Integrable (U₂ k) :=
    hm.mono' (hC₂' k).aestronglyMeasurable (Eventually.of_forall (hM₂ k))
  -- Pointwise support bound for U₀ k and U₂ k on [-2 * 2^k, 2 * 2^k].
  have hsupp_bound : ∀ k : ℕ, ∀ x : ℝ,
      ‖U₀ k x‖ ≤ Set.indicator (Set.Icc (-(2 * (2 : ℝ) ^ k)) (2 * (2 : ℝ) ^ k))
          (fun _ => 50 * B * (4 : ℝ) ^ k * Real.exp (-a ^ 2 * (4 : ℝ) ^ k)) x ∧
      ‖U₂ k x‖ ≤ Set.indicator (Set.Icc (-(2 * (2 : ℝ) ^ k)) (2 * (2 : ℝ) ^ k))
          (fun _ => 50 * B * (4 : ℝ) ^ k * Real.exp (-a ^ 2 * (4 : ℝ) ^ k)) x := by
    intro k x
    by_cases hmem : scale k * x ∈ tsupport φ
    · have hlow : a ≤ |scale k * x| := ha_ts _ hmem
      have hhigh : |scale k * x| ≤ 2 := (hs hmem).2
      have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      have hsc_pos : (0 : ℝ) < scale k := by unfold scale; positivity
      have hsc_mul : scale k * (2 : ℝ) ^ k = 1 := by
        unfold scale; rw [one_div, inv_pow, inv_mul_cancel₀ h2k_pos.ne']
      have hax : a * (2 : ℝ) ^ k ≤ |x| := by
        rw [abs_mul, abs_of_pos hsc_pos] at hlow
        have := mul_le_mul_of_nonneg_right hlow h2k_pos.le
        calc a * (2 : ℝ) ^ k ≤ scale k * |x| * (2 : ℝ) ^ k := this
          _ = (scale k * (2 : ℝ) ^ k) * |x| := by ring
          _ = |x| := by rw [hsc_mul, one_mul]
      have hx2 : |x| ≤ 2 * (2 : ℝ) ^ k := by
        rw [abs_mul, abs_of_pos hsc_pos] at hhigh
        have := mul_le_mul_of_nonneg_right hhigh h2k_pos.le
        calc |x| = (scale k * (2 : ℝ) ^ k) * |x| := by rw [hsc_mul, one_mul]
          _ = scale k * |x| * (2 : ℝ) ^ k := by ring
          _ ≤ 2 * (2 : ℝ) ^ k := this
      have hxIcc : x ∈ Set.Icc (-(2 * (2 : ℝ) ^ k)) (2 * (2 : ℝ) ^ k) := abs_le.mp hx2
      have h4k : ((2 : ℝ) ^ k) ^ 2 = (4 : ℝ) ^ k := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      have hxsq_ge : a ^ 2 * (4 : ℝ) ^ k ≤ x ^ 2 := by
        have h1' : (a * (2 : ℝ) ^ k) ^ 2 ≤ |x| ^ 2 :=
          pow_le_pow_left₀ (by positivity) hax 2
        rw [sq_abs, mul_pow, h4k] at h1'
        exact h1'
      have hxsq_le : 1 + x ^ 2 ≤ 5 * (4 : ℝ) ^ k := by
        have h1' : |x| ^ 2 ≤ (2 * (2 : ℝ) ^ k) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg x) hx2 2
        rw [sq_abs, mul_pow, h4k] at h1'
        have h4ge1 : (1 : ℝ) ≤ (4 : ℝ) ^ k := one_le_pow₀ (by norm_num)
        linarith
      have hexp_le : gauss x ≤ Real.exp (-a ^ 2 * (4 : ℝ) ^ k) := by
        unfold gauss
        apply Real.exp_le_exp.mpr
        linarith
      have hmaj : major B x ≤ 50 * B * (4 : ℝ) ^ k * Real.exp (-a ^ 2 * (4 : ℝ) ^ k) := by
        unfold major
        have h1' : 10 * B * (1 + x ^ 2) ≤ 50 * B * (4 : ℝ) ^ k := by nlinarith
        exact mul_le_mul h1' hexp_le (Real.exp_nonneg _) (by positivity)
      rw [Set.indicator_of_mem hxIcc]
      exact ⟨(hM₀ k x).trans hmaj, (hM₂ k x).trans hmaj⟩
    · have hφ' : scale k * x ∉ tsupport (deriv φ) := fun h => hmem (tsupport_deriv_subset h)
      have hz₀ : φ (scale k * x) = 0 := image_eq_zero_of_notMem_tsupport hmem
      have hz₁ : deriv φ (scale k * x) = 0 := deriv_of_notMem_tsupport hmem
      have hz₂ : deriv (deriv φ) (scale k * x) = 0 := deriv_of_notMem_tsupport hφ'
      have hU0 : U₀ k x = 0 := by simp [U₀, complexify, f₀, hz₀]
      have hU2 : U₂ k x = 0 := by simp [U₂, complexify, f₂, hz₀, hz₁, hz₂]
      rw [hU0, hU2, norm_zero]
      have hind : 0 ≤ Set.indicator (Set.Icc (-(2 * (2 : ℝ) ^ k)) (2 * (2 : ℝ) ^ k))
          (fun _ => 50 * B * (4 : ℝ) ^ k * Real.exp (-a ^ 2 * (4 : ℝ) ^ k)) x :=
        Set.indicator_nonneg (fun _ _ => by positivity) _
      exact ⟨hind, hind⟩
  have hint_bound : ∀ k : ℕ,
      (∫ x, ‖U₀ k x‖) ≤ 200 * B * (8 : ℝ) ^ k * Real.exp (-a ^ 2 * (4 : ℝ) ^ k) ∧
      (∫ x, ‖U₂ k x‖) ≤ 200 * B * (8 : ℝ) ^ k * Real.exp (-a ^ 2 * (4 : ℝ) ^ k) := by
    intro k
    set c_k := 50 * B * (4 : ℝ) ^ k * Real.exp (-a ^ 2 * (4 : ℝ) ^ k)
    set I_k := Set.Icc (-(2 * (2 : ℝ) ^ k)) (2 * (2 : ℝ) ^ k)
    have hI_int : Integrable (Set.indicator I_k (fun _ : ℝ => c_k)) :=
      (integrable_indicator_iff measurableSet_Icc).mpr
        (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top.ne))
    have hI_val : ∫ x, Set.indicator I_k (fun _ : ℝ => c_k) x =
        200 * B * (8 : ℝ) ^ k * Real.exp (-a ^ 2 * (4 : ℝ) ^ k) := by
      have hlen_nonneg : 0 ≤ 2 * (2 : ℝ) ^ k - -(2 * (2 : ℝ) ^ k) := by
        have : (0 : ℝ) ≤ (2 : ℝ) ^ k := by positivity
        linarith
      rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
        Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal hlen_nonneg]
      have h8k : (2 : ℝ) ^ k * (4 : ℝ) ^ k = (8 : ℝ) ^ k := by rw [← mul_pow]; norm_num
      dsimp only [c_k]
      calc (2 * (2 : ℝ) ^ k - -(2 * (2 : ℝ) ^ k)) *
            (50 * B * (4 : ℝ) ^ k * Real.exp (-a ^ 2 * (4 : ℝ) ^ k))
          = 200 * B * ((2 : ℝ) ^ k * (4 : ℝ) ^ k) * Real.exp (-a ^ 2 * (4 : ℝ) ^ k) := by ring
        _ = 200 * B * (8 : ℝ) ^ k * Real.exp (-a ^ 2 * (4 : ℝ) ^ k) := by rw [h8k]
    constructor
    · calc ∫ x, ‖U₀ k x‖ ≤ ∫ x, Set.indicator I_k (fun _ : ℝ => c_k) x :=
            integral_mono (hI₀ k).norm hI_int (fun x => (hsupp_bound k x).1)
        _ = 200 * B * (8 : ℝ) ^ k * Real.exp (-a ^ 2 * (4 : ℝ) ^ k) := hI_val
    · calc ∫ x, ‖U₂ k x‖ ≤ ∫ x, Set.indicator I_k (fun _ : ℝ => c_k) x :=
            integral_mono (hI₂ k).norm hI_int (fun x => (hsupp_bound k x).2)
        _ = 200 * B * (8 : ℝ) ^ k * Real.exp (-a ^ 2 * (4 : ℝ) ^ k) := hI_val
  -- Explicit upper bound constant C > 0.
  let Iinv := ∫ x : ℝ, (1 + x ^ 2)⁻¹
  have hIinv_pos : 0 < Iinv := by
    have hpos : ∀ x : ℝ, 0 < (1 + x ^ 2)⁻¹ := fun x => by positivity
    have hcont : Continuous (fun x : ℝ => (1 + x ^ 2)⁻¹) :=
      (continuous_const.add (continuous_id.pow 2)).inv₀ (fun x => by dsimp; positivity)
    exact integral_pos_of_integrable_nonneg_nonzero hcont
      integrable_inv_one_add_sq (fun x => (hpos x).le) (ne_of_gt (hpos 0))
  let C := 200 * B * (1 + 1 / (2 * Real.pi) ^ 2) * Iinv
  have hC_pos : 0 < C := by dsimp [C]; positivity
  have hupper : ∀ k : ℕ,
      eLpNorm (𝓕 (truncGauss φ k)) 1 volume ≤
        ENNReal.ofReal (C * (8 : ℝ) ^ k * Real.exp (-a ^ 2 * (4 : ℝ) ^ k)) := by
    intro k
    rw [trunc_eq]
    have hb := fourierBound (U₀ k) (hI₀ k) (by rw [hD₀eq]; exact hI₁ k)
      (by rw [hD₀eq, hD₁eq]; exact hI₂ k)
      (fun x => (hD₀ k x).differentiableAt)
      (by rw [hD₀eq]; exact fun x => (hD₁ k x).differentiableAt)
    rw [hD₀eq, hD₁eq] at hb
    refine hb.trans (ENNReal.ofReal_le_ofReal ?_)
    have h0 := (hint_bound k).1
    have h2 := (hint_bound k).2
    have hsum : (∫ x, ‖U₀ k x‖) + (∫ x, ‖U₂ k x‖) / (2 * Real.pi) ^ 2 ≤
        200 * B * (1 + 1 / (2 * Real.pi) ^ 2) * (8 : ℝ) ^ k * Real.exp (-a ^ 2 * (4 : ℝ) ^ k) := by
      have h2' : (∫ x, ‖U₂ k x‖) / (2 * Real.pi) ^ 2 ≤
          200 * B * (8 : ℝ) ^ k * Real.exp (-a ^ 2 * (4 : ℝ) ^ k) / (2 * Real.pi) ^ 2 :=
        div_le_div_of_nonneg_right h2 (by positivity)
      calc (∫ x, ‖U₀ k x‖) + (∫ x, ‖U₂ k x‖) / (2 * Real.pi) ^ 2
          ≤ 200 * B * (8 : ℝ) ^ k * Real.exp (-a ^ 2 * (4 : ℝ) ^ k) +
              200 * B * (8 : ℝ) ^ k * Real.exp (-a ^ 2 * (4 : ℝ) ^ k) / (2 * Real.pi) ^ 2 :=
            add_le_add h0 h2'
        _ = 200 * B * (1 + 1 / (2 * Real.pi) ^ 2) * (8 : ℝ) ^ k *
              Real.exp (-a ^ 2 * (4 : ℝ) ^ k) := by ring
    have := mul_le_mul_of_nonneg_right hsum hIinv_pos.le
    calc ((∫ x, ‖U₀ k x‖) + (∫ x, ‖U₂ k x‖) / (2 * Real.pi) ^ 2) * Iinv
        ≤ 200 * B * (1 + 1 / (2 * Real.pi) ^ 2) * (8 : ℝ) ^ k *
            Real.exp (-a ^ 2 * (4 : ℝ) ^ k) * Iinv := this
      _ = C * (8 : ℝ) ^ k * Real.exp (-a ^ 2 * (4 : ℝ) ^ k) := by dsimp [C]; ring
  -- Matching lower bound via Fourier inversion.
  have hlower : ∀ x₀ : ℝ, φ x₀ ≠ 0 → ∀ k : ℕ,
      ENNReal.ofReal (φ x₀ * Real.exp (-x₀ ^ 2 * (4 : ℝ) ^ k)) ≤
        eLpNorm (𝓕 (truncGauss φ k)) 1 volume := by
    intro x₀ hx₀ k
    have hF_fin : eLpNorm (𝓕 (truncGauss φ k)) 1 volume < ⊤ :=
      (hupper k).trans_lt ENNReal.ofReal_lt_top
    have hI_F : Integrable (𝓕 (truncGauss φ k)) volume := by
      rw [← memLp_one_iff_integrable]
      have hcont_F : Continuous (𝓕 (truncGauss φ k)) := by
        have hI_G' : Integrable (truncGauss φ k) volume := by rw [trunc_eq]; exact hI₀ k
        exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
          (innerSL ℝ).continuous₂ hI_G'
      exact ⟨hcont_F.aestronglyMeasurable, hF_fin⟩
    have hI_G : Integrable (truncGauss φ k) volume := by rw [trunc_eq]; exact hI₀ k
    have hC_G : Continuous (truncGauss φ k) := by rw [trunc_eq]; exact hC₀ k
    let xk : ℝ := (2 : ℝ) ^ k * x₀
    have hinv := hI_G.fourierInv_fourier_eq hI_F (hC_G.continuousAt (x := xk))
    have hnorm_le : ‖truncGauss φ k xk‖ ≤ ∫ ξ, ‖𝓕 (truncGauss φ k) ξ‖ := by
      rw [← hinv, Real.fourierInv_eq]
      exact (norm_integral_le_integral_norm _).trans_eq (by simp_rw [Circle.norm_smul])
    have hval : ‖truncGauss φ k xk‖ = φ x₀ * Real.exp (-x₀ ^ 2 * (4 : ℝ) ^ k) := by
      have harg : (2 : ℝ) ^ (-(k : ℤ)) * xk = x₀ := by
        dsimp only [xk]
        rw [zpow_neg, zpow_natCast, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
      have hsq : -xk ^ 2 = -x₀ ^ 2 * (4 : ℝ) ^ k := by
        dsimp only [xk]
        have h4k : ((2 : ℝ) ^ k) ^ 2 = (4 : ℝ) ^ k := by
          rw [← pow_mul, mul_comm, pow_mul]; norm_num
        rw [mul_pow, h4k]; ring
      rw [truncGauss, harg, hsq, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (hφrange x₀).1 (Real.exp_nonneg _))]
    rw [← hval]
    have hl1 : ENNReal.ofReal (∫ ξ, ‖𝓕 (truncGauss φ k) ξ‖) =
        eLpNorm (𝓕 (truncGauss φ k)) 1 volume := by
      rw [eLpNorm_one_eq_lintegral_enorm,
        ofReal_integral_eq_lintegral_ofReal hI_F.norm (Eventually.of_forall (fun _ => norm_nonneg _))]
      simp_rw [ofReal_norm]
    rw [← hl1]
    exact ENNReal.ofReal_le_ofReal hnorm_le
  -- Exact decay rate 4^{-k} log ‖Ĝ_k‖_{L¹} → -a².
  have hrate : Tendsto (fun k : ℕ =>
      Real.log (eLpNorm (𝓕 (truncGauss φ k)) 1 volume).toReal / (4 : ℝ) ^ k)
      atTop (𝓝 (-a ^ 2)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨x₀, hx₀⟩ := hne
    -- Pick x₁ with φ x₁ ≠ 0 and x₁² < a² + ε / 2.
    have hS_ne : {r : ℝ | ∃ x : ℝ, φ x ≠ 0 ∧ r = |x|}.Nonempty := ⟨|x₀|, x₀, hx₀, rfl⟩
    have hδ_pos : 0 < min 1 (ε / (12 : ℝ)) := by positivity
    obtain ⟨r₁, ⟨x₁, hx₁, rfl⟩, hr₁_lt⟩ := Real.lt_sInf_add_pos hS_ne hδ_pos
    have hx₁_sq : x₁ ^ 2 < a ^ 2 + ε / 2 := by
      have h1' : |x₁| < a + min 1 (ε / 12) := hr₁_lt
      have h2' : min 1 (ε / 12) ≤ 1 := min_le_left _ _
      have h3' : min 1 (ε / 12) ≤ ε / 12 := min_le_right _ _
      have h4' : x₁ ^ 2 = |x₁| ^ 2 := (sq_abs x₁).symm
      rw [h4']
      have h5' : |x₁| ^ 2 < (a + min 1 (ε / 12)) ^ 2 :=
        pow_lt_pow_left₀ h1' (abs_nonneg x₁) (by norm_num)
      nlinarith
    have hφx₁_pos : 0 < φ x₁ := lt_of_le_of_ne (hφrange x₁).1 (Ne.symm hx₁)
    have hterm_low : Tendsto (fun k : ℕ => Real.log (φ x₁) / (4 : ℝ) ^ k) atTop (𝓝 0) := by
      have h4 : Tendsto (fun k : ℕ => (4 : ℝ) ^ k) atTop atTop :=
        tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
      exact tendsto_const_nhds.div_atTop h4
    have hterm_up1 : Tendsto (fun k : ℕ => Real.log C / (4 : ℝ) ^ k) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
    have hterm_up2 : Tendsto (fun k : ℕ => (k : ℝ) * Real.log 8 / (4 : ℝ) ^ k) atTop (𝓝 0) := by
      have h1' : Tendsto (fun k : ℕ => (k : ℝ) / (4 : ℝ) ^ k) atTop (𝓝 0) := by
        simpa [Real.rpow_natCast] using
          tendsto_pow_const_div_const_pow_of_one_lt 1 (show (1 : ℝ) < 4 by norm_num)
      have h2' := h1'.mul_const (Real.log 8)
      rw [zero_mul] at h2'
      exact h2'.congr fun k => by ring
    have hev_low : ∀ᶠ k : ℕ in atTop, -(ε / 2) < Real.log (φ x₁) / (4 : ℝ) ^ k :=
      hterm_low.eventually (Ioi_mem_nhds (by linarith))
    have hev_up : ∀ᶠ k : ℕ in atTop,
        Real.log C / (4 : ℝ) ^ k + (k : ℝ) * Real.log 8 / (4 : ℝ) ^ k < ε := by
      have hsum := hterm_up1.add hterm_up2
      rw [add_zero] at hsum
      exact hsum.eventually (Iio_mem_nhds hε)
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hev_low.and hev_up)
    refine ⟨N, fun k hk => ?_⟩
    obtain ⟨hl_ev, hu_ev⟩ := hN k hk
    set L := (eLpNorm (𝓕 (truncGauss φ k)) 1 volume).toReal
    have h4k_pos : (0 : ℝ) < (4 : ℝ) ^ k := by positivity
    have hL_ge : φ x₁ * Real.exp (-x₁ ^ 2 * (4 : ℝ) ^ k) ≤ L := by
      have h1' := hlower x₁ hx₁ k
      have hfin : eLpNorm (𝓕 (truncGauss φ k)) 1 volume ≠ ⊤ :=
        ((hupper k).trans_lt ENNReal.ofReal_lt_top).ne
      have h2' := ENNReal.toReal_mono hfin h1'
      rwa [ENNReal.toReal_ofReal (by positivity)] at h2'
    have hL_le : L ≤ C * (8 : ℝ) ^ k * Real.exp (-a ^ 2 * (4 : ℝ) ^ k) := by
      have h1' := hupper k
      have h2' := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1'
      rwa [ENNReal.toReal_ofReal (by positivity)] at h2'
    have hL_pos : 0 < L := lt_of_lt_of_le (by positivity) hL_ge
    have hlog_ge : Real.log (φ x₁) - x₁ ^ 2 * (4 : ℝ) ^ k ≤ Real.log L := by
      have := Real.log_le_log (by positivity) hL_ge
      rw [Real.log_mul hφx₁_pos.ne' (Real.exp_ne_zero _), Real.log_exp] at this
      linarith
    have hlog_le : Real.log L ≤ Real.log C + (k : ℝ) * Real.log 8 - a ^ 2 * (4 : ℝ) ^ k := by
      have := Real.log_le_log hL_pos hL_le
      rw [Real.log_mul (by positivity) (Real.exp_ne_zero _),
        Real.log_mul hC_pos.ne' (by positivity), Real.log_pow, Real.log_exp] at this
      linarith
    have hdiv_ge : Real.log (φ x₁) / (4 : ℝ) ^ k - x₁ ^ 2 ≤ Real.log L / (4 : ℝ) ^ k := by
      have := div_le_div_of_nonneg_right hlog_ge h4k_pos.le
      rw [sub_div, mul_div_cancel_right₀ _ h4k_pos.ne'] at this
      exact this
    have hdiv_le : Real.log L / (4 : ℝ) ^ k ≤
        Real.log C / (4 : ℝ) ^ k + (k : ℝ) * Real.log 8 / (4 : ℝ) ^ k - a ^ 2 := by
      have := div_le_div_of_nonneg_right hlog_le h4k_pos.le
      rw [sub_div, add_div, mul_div_cancel_right₀ _ h4k_pos.ne'] at this
      exact this
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  exact ⟨⟨ha_gt, ha_le⟩, ⟨C, hC_pos, hupper⟩, hlower, hrate⟩

end OMA.Aux_mo_78067_c2

theorem OMA.solution : type_of% @OMA.S_mo_78067_c2.main :=
  ⟨OMA.Aux_mo_78067_c2.parent_decay, OMA.Aux_mo_78067_c2.sharp_rate_proof⟩
