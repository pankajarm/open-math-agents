import OMAStatements.S_mo_383427_c2
import Mathlib

namespace C2_383427
open MeasureTheory Set Filter Topology OMA.S_mo_383427_c2

lemma exp_ac {f : ℝ → ℝ} {a b : ℝ} (hf : AbsolutelyContinuousOnInterval f a b) :
    AbsolutelyContinuousOnInterval (fun x => Real.exp (f x)) a b := by
  obtain ⟨C, hC⟩ := hf.exists_bound
  have hL : ∀ x ∈ uIcc a b, ∀ y ∈ uIcc a b,
      dist (Real.exp (f x)) (Real.exp (f y)) ≤ Real.exp C * dist (f x) (f y) := by
    intro x hx y hy
    have h1 := (convex_Iic C).norm_image_sub_le_of_norm_deriv_le (f := Real.exp)
      (C := Real.exp C) (x := f y) (y := f x)
      (fun z _ => Real.differentiableAt_exp) (fun z hz => by
        rw [Real.deriv_exp, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.mpr hz)
      ((le_abs_self _).trans (hC y hy)) ((le_abs_self _).trans (hC x hx))
    exact h1
  have h0 := Tendsto.const_mul (Real.exp C) hf
  rw [mul_zero] at h0
  refine squeeze_zero' (Eventually.of_forall fun E => Finset.sum_nonneg fun _ _ => dist_nonneg) ?_ h0
  filter_upwards [mem_inf_of_right (mem_principal_self _)] with E hE
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi => hL _ (hE.1 i hi).1 _ (hE.1 i hi).2

lemma cst {f : ℝ → ℝ} (hf : AbsolutelyContinuousOnInterval f 0 1)
    (h0 : ∀ᵐ x, x ∈ uIcc (0 : ℝ) 1 → HasDerivAt f 0 x) : ∀ x ∈ uIcc (0 : ℝ) 1, f x = f 0 := by
  obtain ⟨C, hC⟩ := hf.const_of_ae_hasDerivAt_zero h0
  intro x hx
  rw [hC x hx, hC 0 left_mem_uIcc]

/-- `∫₀ˣ k` -/
noncomputable def T (k : ℝ → ℝ) (x : ℝ) : ℝ := ∫ y in (0 : ℝ)..x, k y

lemma T_ac {k : ℝ → ℝ} (hk : IntervalIntegrable k volume 0 1) :
    AbsolutelyContinuousOnInterval (T k) 0 1 :=
  hk.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc

lemma T_deriv {k : ℝ → ℝ} (hk : IntervalIntegrable k volume 0 1) :
    ∀ᵐ x, x ∈ uIcc (0 : ℝ) 1 → HasDerivAt (T k) (k x) x := by
  filter_upwards [hk.ae_hasDerivAt_integral] with x hx h
  exact hx h 0 left_mem_uIcc

/-- the solution `w = a f` of `w' + s k w = h`, `w(0) = 0` -/
noncomputable def W (k : ℝ → ℝ) (s : ℝ) (h : ℝ → ℝ) (x : ℝ) : ℝ :=
  Real.exp (-s * T k x) * T (fun y => Real.exp (s * T k y) * h y) x

lemma Eh_int {k h : ℝ → ℝ} {s : ℝ} (hk : IntervalIntegrable k volume 0 1)
    (hh : IntervalIntegrable h volume 0 1) :
    IntervalIntegrable (fun y => Real.exp (s * T k y) * h y) volume 0 1 :=
  hh.continuousOn_mul (exp_ac ((T_ac hk).const_mul s)).continuousOn

lemma W_ac {k h : ℝ → ℝ} {s : ℝ} (hk : IntervalIntegrable k volume 0 1)
    (hh : IntervalIntegrable h volume 0 1) : AbsolutelyContinuousOnInterval (W k s h) 0 1 :=
  (exp_ac ((T_ac hk).const_mul (-s))).fun_mul (T_ac (Eh_int hk hh))

lemma kW_int {k w : ℝ → ℝ} (hk : IntervalIntegrable k volume 0 1)
    (hw : AbsolutelyContinuousOnInterval w 0 1) :
    IntervalIntegrable (fun x => k x * w x) volume 0 1 := hk.mul_continuousOn hw.continuousOn

lemma W_zero (k h : ℝ → ℝ) (s : ℝ) : W k s h 0 = 0 := by simp [W, T]

lemma W_eq {k h : ℝ → ℝ} {s : ℝ} (hk : IntervalIntegrable k volume 0 1)
    (hh : IntervalIntegrable h volume 0 1) :
    ∀ x ∈ uIcc (0 : ℝ) 1, W k s h x = ∫ y in (0 : ℝ)..x, (h y - s * (k y * W k s h y)) := by
  have hi : IntervalIntegrable (fun y => h y - s * (k y * W k s h y)) volume 0 1 :=
    hh.sub ((kW_int hk (W_ac hk hh)).const_mul s)
  have h1 := cst ((W_ac (s := s) hk hh).fun_sub (T_ac hi)) (by
    filter_upwards [T_deriv hk, T_deriv (Eh_int (s := s) hk hh), T_deriv hi] with x e1 e2 e3 hx
    have d := (((e1 hx).const_mul (-s)).exp.mul (e2 hx)).sub (e3 hx)
    convert! d using 1
    have : Real.exp (-s * T k x) * (Real.exp (s * T k x) * h x) = h x := by
      rw [← mul_assoc, ← Real.exp_add]; simp
    rw [this]
    simp only [W]
    ring)
  intro x hx
  have h2 := h1 x hx
  simp only [W_zero] at h2
  simp only [T, intervalIntegral.integral_same, sub_zero] at h2
  linarith

lemma uniq (a : ℝ → ℝ) (ha : ∀ x ∈ Icc (0 : ℝ) 1, 0 < a x)
    (hk : IntervalIntegrable (fun x => 1 / a x) volume 0 1) (s : ℝ) (h f₁ f₂ : ℝ → ℝ)
    (hf₁ : InDomain a f₁ (fun x => h x - s * f₁ x))
    (hf₂ : InDomain a f₂ (fun x => h x - s * f₂ x)) : EqOn f₁ f₂ (Icc 0 1) := by
  have u01 : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  intro x hx
  obtain ⟨i1, j1, p1⟩ := hf₁
  obtain ⟨i2, j2, p2⟩ := hf₂
  have d1 : ∀ x ∈ Icc (0 : ℝ) 1, T (fun y => h y - s * f₁ y) x - T (fun y => h y - s * f₂ y) x =
      a x * (f₁ x - f₂ x) := by
    intro x hx
    rw [mul_sub, p1 x hx, p2 x hx]; rfl
  have c1 := cst ((exp_ac ((T_ac hk).const_mul s)).fun_mul ((T_ac j1).fun_sub (T_ac j2))) (by
    filter_upwards [T_deriv hk, T_deriv j1, T_deriv j2] with x e1 e2 e3 hx
    have d := ((e1 hx).const_mul s).exp.mul ((e2 hx).sub (e3 hx))
    convert! d using 1
    simp only [Pi.sub_apply]
    rw [d1 x (u01 ▸ hx)]
    have := (ha x (u01 ▸ hx)).ne'
    field_simp
    ring) x (u01 ▸ hx)
  rw [d1 x hx] at c1
  have t0 : ∀ g, T g 0 = 0 := fun g => by simp [T]
  rw [t0, t0, t0, sub_zero, mul_zero] at c1
  have c2 := (mul_eq_zero.mp c1).resolve_left (Real.exp_pos _).ne'
  have c3 := (mul_eq_zero.mp c2).resolve_left (ha x hx).ne'
  linarith

lemma exist (a : ℝ → ℝ) (ha : ∀ x ∈ Icc (0 : ℝ) 1, 0 < a x)
    (hk : IntervalIntegrable (fun x => 1 / a x) volume 0 1) (s : ℝ) (hs : 0 < s) (h : ℝ → ℝ)
    (hh : IntervalIntegrable h volume 0 1) :
    ∃ f : ℝ → ℝ, InDomain a f (fun x => h x - s * f x) ∧
          s * (∫ x in (0 : ℝ)..1, |f x|) ≤ ∫ x in (0 : ℝ)..1, |h x| ∧
          ∀ f₁ : ℝ → ℝ, InDomain a f₁ (fun x => h x - s * f₁ x) → EqOn f₁ f (Icc 0 1) := by
  have u01 : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  set k : ℝ → ℝ := fun x => 1 / a x with hkdef
  have fint := kW_int hk (W_ac (s := s) hk hh)
  have sol : InDomain a (fun x => k x * W k s h x) (fun x => h x - s * (k x * W k s h x)) := by
    refine ⟨fint, hh.sub (fint.const_mul s), fun x hx => ?_⟩
    rw [← W_eq hk hh x (u01 ▸ hx)]
    have := (ha x hx).ne'
    simp only [hkdef]
    field_simp
  refine ⟨_, sol, ?_, ?_⟩
  · have hh' : IntervalIntegrable (fun x => |h x|) volume 0 1 := hh.abs
    have fint' := kW_int hk (W_ac (s := s) hk hh')
    have hle : ∀ x ∈ Icc (0 : ℝ) 1, |W k s h x| ≤ W k s (fun x => |h x|) x := by
      intro x hx
      rw [W, W, abs_mul, abs_of_pos (Real.exp_pos _)]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      refine (intervalIntegral.abs_integral_le_integral_abs hx.1).trans (le_of_eq ?_)
      refine intervalIntegral.integral_congr fun y _ => ?_
      simp only [abs_mul, abs_of_pos (Real.exp_pos _)]
    have e1 := W_eq (s := s) hk hh' 1 right_mem_uIcc
    rw [intervalIntegral.integral_sub hh' (fint'.const_mul s),
      intervalIntegral.integral_const_mul] at e1
    have e2 : 0 ≤ W k s (fun x => |h x|) 1 := (abs_nonneg _).trans (hle 1 ⟨zero_le_one, le_rfl⟩)
    have e3 : ∫ x in (0 : ℝ)..1, |k x * W k s h x| ≤
        ∫ x in (0 : ℝ)..1, k x * W k s (fun x => |h x|) x := by
      refine intervalIntegral.integral_mono_on zero_le_one fint.abs fint' fun x hx => ?_
      have k0 : 0 < k x := one_div_pos.mpr (ha x hx)
      rw [abs_mul, abs_of_pos k0]
      exact mul_le_mul_of_nonneg_left (hle x hx) k0.le
    have := mul_le_mul_of_nonneg_left e3 hs.le
    linarith
  · exact fun f₁ hf₁ => uniq a ha hk s h f₁ _ hf₁ sol

lemma dense (a : ℝ → ℝ) (ha : ∀ x ∈ Icc (0 : ℝ) 1, 0 < a x)
    (hk : IntervalIntegrable (fun x => 1 / a x) volume 0 1) (f : ℝ → ℝ)
    (hf : IntervalIntegrable f volume 0 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ f₁ g₁ : ℝ → ℝ, InDomain a f₁ g₁ ∧ ∫ x in (0 : ℝ)..1, |f x - f₁ x| ≤ ε := by
  have u01 : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  set μ := (volume : Measure ℝ).restrict (Ioc 0 1) with hμ
  have hk' : Integrable (fun x => 1 / a x) μ := (intervalIntegrable_iff_integrableOn_Ioc_of_le
    zero_le_one).mp hk
  have hf' : Integrable f μ := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hf
  have hpos : ∀ᵐ x ∂μ, 0 < a x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact ha x ⟨hx.1.le, hx.2⟩
  let d : ℝ → NNReal := fun x => Real.toNNReal (1 / a x)
  have dm : AEMeasurable d μ := hk'.aemeasurable.real_toNNReal
  let m := μ.withDensity (fun x => (d x : ENNReal))
  have mfin : IsFiniteMeasure m := by
    have h1 : m = μ.withDensity (fun x => ENNReal.ofReal (1 / a x)) := rfl
    rw [h1]
    exact isFiniteMeasure_withDensity_ofReal hk'.2
  have hF : Integrable (fun x => a x * f x) m := by
    rw [integrable_withDensity_iff_integrable_smul₀ dm]
    refine hf'.congr ?_
    filter_upwards [hpos] with x hx
    rw [NNReal.smul_def, Real.coe_toNNReal _ (one_div_pos.mpr hx).le, smul_eq_mul]
    field_simp
  obtain ⟨g, gs, gd, hg⟩ := MemLp.exist_eLpNorm_sub_le (μ := m) ENNReal.one_ne_top le_rfl
    (memLp_one_iff_integrable.mpr hF) (half_pos hε)
  have gint : Integrable g m := gd.continuous.integrable_of_hasCompactSupport gs
  have hg1 : ∫ x, |a x * f x - g x| ∂m ≤ ε / 2 := by
    rw [eLpNorm_one_eq_lintegral_enorm] at hg
    have := integral_norm_eq_lintegral_enorm (hF.sub gint).aestronglyMeasurable
    simp only [Pi.sub_apply, Real.norm_eq_abs] at this hg
    rw [this]
    exact ENNReal.toReal_le_of_le_ofReal (half_pos hε).le hg
  -- cut off near `0`
  let c : ℕ → ℝ → ℝ := fun n x => g x * min (n * |x|) 1
  have hlim : Tendsto (fun n => ∫ x, |g x - c n x| ∂m) atTop (𝓝 (∫ x, (0 : ℝ) ∂m)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => |g x|) (fun n => ?_) gint.abs
      (fun n => ae_of_all _ fun x => ?_) ?_
    · have := gd.continuous
      exact (by fun_prop : Continuous fun x => |g x - g x * min (n * |x|) 1|).aestronglyMeasurable
    · have h1 : 0 ≤ min ((n : ℝ) * |x|) 1 := le_min (by positivity) zero_le_one
      have h2 : min ((n : ℝ) * |x|) 1 ≤ 1 := min_le_right _ _
      rw [Real.norm_eq_abs, abs_abs, show g x - c n x = g x * (1 - min (n * |x|) 1) by
        simp only [c]; ring, abs_mul]
      refine mul_le_of_le_one_right (abs_nonneg _) ?_
      rw [abs_le]; constructor <;> linarith
    · have h0 : ∀ᵐ x ∂m, x ∈ Ioc (0 : ℝ) 1 :=
        (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioc)
      filter_upwards [h0] with x hx
      refine tendsto_const_nhds.congr' ?_
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / x)
      filter_upwards [eventually_ge_atTop N] with n hn
      have h3 : 1 ≤ (n : ℝ) * |x| := by
        rw [abs_of_pos hx.1]
        rw [div_lt_iff₀ hx.1] at hN
        have : (N : ℝ) ≤ n := by exact_mod_cast hn
        nlinarith [hx.1]
      simp [c, min_eq_right h3]
  rw [integral_zero] at hlim
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds (half_pos hε))).exists
  set w := c n with hw
  have wac : AbsolutelyContinuousOnInterval w 0 1 := by
    have h1 : AbsolutelyContinuousOnInterval g 0 1 := by
      obtain ⟨K, hK⟩ := (gd.of_le (by exact_mod_cast le_top : (1 : WithTop ℕ∞) ≤ _)).contDiffOn.exists_lipschitzOnWith one_ne_zero
        (convex_uIcc (0 : ℝ) 1) isCompact_uIcc
      exact hK.absolutelyContinuousOnInterval
    have h2 : LipschitzWith (Real.toNNReal n) (fun x : ℝ => min ((n : ℝ) * |x|) 1) := by
      refine LipschitzWith.min_const (LipschitzWith.of_dist_le_mul fun x y => ?_) 1
      rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, Nat.abs_cast,
        Real.coe_toNNReal _ (Nat.cast_nonneg n)]
      exact mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub x y) (Nat.cast_nonneg n)
    exact h1.fun_mul h2.lipschitzOnWith.absolutelyContinuousOnInterval
  have w0 : w 0 = 0 := by simp [hw, c]
  have wint : Integrable w m := by
    have := gd.continuous
    refine gint.abs.mono' (by fun_prop : Continuous fun x => g x * min (n * |x|) 1).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    have h1 : 0 ≤ min ((n : ℝ) * |x|) 1 := le_min (by positivity) zero_le_one
    rw [Real.norm_eq_abs, hw]
    simp only [c, abs_mul, abs_of_nonneg h1]
    exact mul_le_of_le_one_right (abs_nonneg _) (min_le_right _ _)
  refine ⟨fun x => 1 / a x * w x, deriv w, ⟨kW_int hk wac, wac.intervalIntegrable_deriv,
    fun x hx => ?_⟩, ?_⟩
  · have h1 := (wac.mono (c := 0) (d := x) (by
      rw [u01, uIcc_of_le hx.1]; exact Icc_subset_Icc le_rfl hx.2)).integral_deriv_eq_sub
    rw [h1, w0, sub_zero]
    have := (ha x hx).ne'
    field_simp
  · have e1 : ∫ x in (0 : ℝ)..1, |f x - 1 / a x * w x| = ∫ x, |a x * f x - w x| ∂m := by
      rw [intervalIntegral.integral_of_le zero_le_one, integral_withDensity_eq_integral_smul₀ dm]
      refine integral_congr_ae ?_
      filter_upwards [hpos] with x hx
      have hx' : 0 < 1 / a x := one_div_pos.mpr hx
      rw [NNReal.smul_def, Real.coe_toNNReal _ hx'.le, smul_eq_mul]
      nth_rewrite 2 [← abs_of_pos hx']
      rw [← abs_mul]
      congr 1
      field_simp
    rw [e1]
    have e2 : ∫ x, |a x * f x - w x| ∂m ≤ ∫ x, (|a x * f x - g x| + |g x - w x|) ∂m :=
      integral_mono (hF.sub wint).abs ((hF.sub gint).abs.add (gint.sub wint).abs)
        fun x => abs_sub_le _ _ _
    have e3 : ∫ x, (|a x * f x - g x| + |g x - w x|) ∂m =
        ∫ x, |a x * f x - g x| ∂m + ∫ x, |g x - w x| ∂m :=
      integral_add (hF.sub gint).abs (gint.sub wint).abs
    linarith

end C2_383427

theorem OMA.solution : type_of% @OMA.S_mo_383427_c2.main :=
  fun a ha hk => ⟨C2_383427.exist a ha hk, C2_383427.dense a ha hk⟩
