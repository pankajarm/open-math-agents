import OMAStatements.S_arxiv_2206_10180_c2
import Mathlib

/-!
Proof. Write `f_p` for the density of the circular copula and perturb it by `ε φ`, where `φ` is a mixed second difference of
translates of the radial function `M(w) = (2|w|² - r²) 1_{|w| < r}`. The marginals of `φ` vanish and the logarithmic potential
of `M` is the nonnegative function `(π/4) (r² - |z|²)₊²`. Hence `∫∫ log|v - w| f_p(v) φ(w)` is an average of mixed second
differences of `f_p`, which are positive, uniformly for `p` in `[2,3]`. Since `|z|^β = 1 + β log|z| + O(β²)`, the first order term
of `S_β` in `ε` is positive for small `β`.
-/

namespace OMA.S_arxiv_2206_10180_c2

open MeasureTheory Real Set Filter Topology

/-! ### The Beta integral and the marginals -/

noncomputable def kc (p : ℝ) : ℝ := Gamma (1 - 1 / p) * Gamma (1 + 1 / p)

lemma kc_pos {p : ℝ} (hp : 1 < p) : 0 < kc p := by
  have h0 : 0 < 1 / p := by positivity
  have h1 : 1 / p < 1 := by rw [div_lt_one (by linarith)]; exact hp
  exact mul_pos (Gamma_pos_of_pos (by linarith)) (Gamma_pos_of_pos (by linarith))

lemma beta_int {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ x in Ioo (0:ℝ) 1, x ^ (a - 1) * (1 - x) ^ (b - 1) = Gamma a * Gamma b / Gamma (a + b) := by
  have h := ProbabilityTheory.beta_eq_betaIntegralReal a b ha hb
  rw [ProbabilityTheory.beta] at h
  rw [h, Complex.betaIntegral, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    ← RCLike.re_eq_complex_re]
  have hI : Integrable (fun x : ℝ => (x : ℂ) ^ ((a : ℂ) - 1) * (1 - (x : ℂ)) ^ ((b : ℂ) - 1))
      (volume.restrict (Ioo (0:ℝ) 1)) := by
    have h3 := Complex.betaIntegral_convergent (u := a) (v := b) (by simpa using ha) (by simpa using hb)
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at h3
    exact h3
  rw [← integral_re hI]
  refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
  have h1 : (x : ℂ) ^ ((a : ℂ) - 1) = ((x ^ (a - 1) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow hx.1.le]; push_cast; rfl
  have h2 : (1 - (x : ℂ)) ^ ((b : ℂ) - 1) = (((1 - x) ^ (b - 1) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow (by linarith [hx.2])]; push_cast; rfl
  simp only [h1, h2]
  rw [← Complex.ofReal_mul]; simp

lemma base_int {p : ℝ} (hp : 1 < p) :
    ∫ u in Ioi (0:ℝ), (if u ^ p < 1 then (1 - u ^ p) ^ (-(1 / p)) else 0) = kc p := by
  have hp0 : 0 < p := by linarith
  have h0 : 0 < 1 / p := by positivity
  have h1 : 1 / p < 1 := by rw [div_lt_one (by linarith)]; exact hp
  have hb := beta_int (a := 1 / p) (b := 1 - 1 / p) h0 (by linarith)
  have hs := integral_comp_rpow_Ioi_of_pos (g := fun v : ℝ =>
    (Ioo (0:ℝ) 1).indicator (fun x => (1 / p) * (x ^ (1 / p - 1) * (1 - x) ^ (1 - 1 / p - 1))) v) hp0
  have hr : ∫ y in Ioi (0:ℝ), (Ioo (0:ℝ) 1).indicator
      (fun x => (1 / p) * (x ^ (1 / p - 1) * (1 - x) ^ (1 - 1 / p - 1))) y = kc p := by
    rw [setIntegral_indicator measurableSet_Ioo, inter_eq_right.2 (fun x hx => hx.1), integral_const_mul, hb, kc,
      add_sub_cancel, Gamma_one, add_comm (1:ℝ), Gamma_add_one h0.ne']
    ring
  rw [← hr, ← hs]
  refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
  have hu0 : (0:ℝ) < u := hu
  have hup : 0 < u ^ p := rpow_pos_of_pos hu0 p
  simp only [smul_eq_mul, indicator, mem_Ioo, hup, true_and]
  split_ifs with h
  · rw [← rpow_mul hu0.le]
    have e : p * (1 / p - 1) = -(p - 1) := by field_simp; ring
    have e2 : 1 - 1 / p - 1 = -(1 / p) := by ring
    rw [e, e2, rpow_neg hu0.le]
    have := (rpow_pos_of_pos hu0 (p - 1)).ne'
    field_simp
  · simp

lemma densityPlus_nonneg {p : ℝ} (hp : 1 < p) (x y : ℝ) : 0 ≤ densityPlus p x y := by
  have := kc_pos hp
  rw [kc] at this
  rw [densityPlus]; split_ifs with h
  · have : 0 ≤ (1 - x ^ p - y ^ p) ^ (1 / p) := rpow_nonneg (by linarith) _
    positivity
  · exact le_rfl

lemma marg_plus {p x : ℝ} (hp : 1 < p) (hx0 : 0 ≤ x) (hx : x < 1) :
    ∫ y in Ioi (0:ℝ), densityPlus p x y = 1 := by
  have hp0 : 0 < p := by linarith
  have hA : 0 < 1 - x ^ p := by linarith [rpow_lt_one hx0 hx hp0]
  set a := (1 - x ^ p) ^ (1 / p) with ha
  have ha0 : 0 < a := rpow_pos_of_pos hA _
  have hap : a ^ p = 1 - x ^ p := by rw [ha, ← rpow_mul hA.le]; simp [hp0.ne']
  have h := integral_comp_mul_left_Ioi (fun y => densityPlus p x y) 0 ha0
  rw [mul_zero] at h
  have h2 : ∫ u in Ioi (0:ℝ), densityPlus p x (a * u) = a⁻¹ := by
    have : ∀ u ∈ Ioi (0:ℝ), densityPlus p x (a * u) =
        (a⁻¹ * (kc p)⁻¹) * (if u ^ p < 1 then (1 - u ^ p) ^ (-(1 / p)) else 0) := by
      intro u hu
      have hu0 : (0:ℝ) < u := hu
      have e : (a * u) ^ p = (1 - x ^ p) * u ^ p := by rw [mul_rpow ha0.le hu0.le, hap]
      rw [densityPlus, e]
      have hiff : x ^ p + (1 - x ^ p) * u ^ p < 1 ↔ u ^ p < 1 := by
        constructor <;> intro h <;> nlinarith
      simp only [hiff]
      split_ifs with h
      · have e3 : 1 - x ^ p - (1 - x ^ p) * u ^ p = (1 - x ^ p) * (1 - u ^ p) := by ring
        rw [e3, mul_rpow hA.le (by linarith), ← ha, rpow_neg (by linarith), ← kc]
        have := (kc_pos hp).ne'
        have : (1 - u ^ p) ^ (1 / p) ≠ 0 := (rpow_pos_of_pos (by linarith) _).ne'
        field_simp
      · simp
    rw [setIntegral_congr_fun measurableSet_Ioi this, integral_const_mul, base_int hp]
    have := (kc_pos hp).ne'
    field_simp
  rw [h2, smul_eq_mul] at h
  have : a⁻¹ ≠ 0 := by positivity
  exact (mul_left_cancel₀ this (by rw [mul_one]; exact h)).symm

/-- The density of the circular copula. -/
noncomputable def f (p : ℝ) (v : ℝ × ℝ) : ℝ := densityPlus p |2 * v.1 - 1| |2 * v.2 - 1|

lemma f_marg {p x : ℝ} (hp : 1 < p) (hx0 : 0 < x) (hx : x < 1) : ∫ y, f p (x, y) = 1 := by
  have hX : |2 * x - 1| < 1 := by rw [abs_lt]; constructor <;> linarith
  have h1 : ∫ y, f p (x, y) = ∫ y, (fun t => densityPlus p |2 * x - 1| |t|) (2 * y - 1) := rfl
  rw [h1]
  have h2 := Measure.integral_comp_mul_left (fun t => densityPlus p |2 * x - 1| |t - 1|) 2
  have h3 : ∫ t : ℝ, densityPlus p |2 * x - 1| |t - 1| = ∫ t : ℝ, densityPlus p |2 * x - 1| |t| :=
    integral_sub_right_eq_self (fun t => densityPlus p |2 * x - 1| |t|) 1
  rw [h3, integral_comp_abs (f := fun t => densityPlus p |2 * x - 1| t), marg_plus hp (abs_nonneg _) hX] at h2
  simpa using h2

lemma f_zero {p : ℝ} (hp : 1 < p) {v : ℝ × ℝ} (h : ¬ (0 < v.1 ∧ v.1 < 1)) : f p v = 0 := by
  have hX : 1 ≤ |2 * v.1 - 1| := by
    rw [le_abs]; by_contra h'; push Not at h'; exact h ⟨by linarith, by linarith⟩
  rw [f, densityPlus, if_neg]
  have := one_le_rpow hX (by linarith : 0 ≤ p)
  have := rpow_nonneg (abs_nonneg (2 * v.2 - 1)) p
  linarith

lemma f_swap (p : ℝ) (v : ℝ × ℝ) : f p v.swap = f p v := by
  simp only [f, densityPlus, Prod.fst_swap, Prod.snd_swap]
  rw [add_comm, sub_right_comm]

lemma f_meas (p : ℝ) : Measurable (f p) := by
  have h1 : Measurable fun v : ℝ × ℝ => |2 * v.1 - 1| ^ p := by fun_prop
  have h2 : Measurable fun v : ℝ × ℝ => |2 * v.2 - 1| ^ p := by fun_prop
  unfold f densityPlus
  refine Measurable.ite (measurableSet_lt (h1.add h2) measurable_const) ?_ measurable_const
  fun_prop

/-- A symmetric nonnegative density whose sections have integral one on `(0,1)` and vanish outside is a copula density. -/
lemma copula_of {h : ℝ × ℝ → ℝ} (hm : Measurable h) (h0 : ∀ v, 0 ≤ h v) (hs : ∀ v, h v.swap = h v)
    (h1 : ∀ x, 0 < x → x < 1 → ∫ y, h (x, y) = 1) (h2 : ∀ v : ℝ × ℝ, ¬ (0 < v.1 ∧ v.1 < 1) → h v = 0) :
    IsCopula (volume.withDensity fun v => ENNReal.ofReal (h v)) := by
  have hm' : Measurable fun v => ENNReal.ofReal (h v) := hm.ennreal_ofReal
  have hsec : ∀ x, ∫⁻ y, ENNReal.ofReal (h (x, y)) = (Ioo (0:ℝ) 1).indicator 1 x := by
    intro x
    by_cases hx : x ∈ Ioo (0:ℝ) 1
    · have hi := h1 x hx.1 hx.2
      have hI : Integrable fun y => h (x, y) := Integrable.of_integral_ne_zero (by rw [hi]; exact one_ne_zero)
      rw [← ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun y => h0 _), hi, indicator_of_mem hx]; simp
    · rw [indicator_of_notMem hx]
      simp [h2 (x, _) hx]
  have key : (volume.withDensity fun v => ENNReal.ofReal (h v)).map Prod.fst = volume.restrict (Icc (0:ℝ) 1) := by
    rw [← restrict_Ioo_eq_restrict_Icc]
    ext s hs'
    rw [Measure.map_apply measurable_fst hs', withDensity_apply _ (measurable_fst hs'),
      show Prod.fst ⁻¹' s = s ×ˢ (univ : Set ℝ) by ext; simp, Measure.volume_eq_prod,
      setLIntegral_prod _ hm'.aemeasurable]
    simp only [Measure.restrict_univ, hsec]
    rw [lintegral_indicator_one₀ measurableSet_Ioo.nullMeasurableSet, Measure.restrict_apply measurableSet_Ioo,
      Measure.restrict_apply hs', inter_comm]
  refine ⟨key, ?_⟩
  rw [← key]
  have hsw : (volume.withDensity fun v => ENNReal.ofReal (h v)).map Prod.swap =
      volume.withDensity fun v => ENNReal.ofReal (h v) := by
    ext s hs'
    rw [Measure.map_apply measurable_swap hs', withDensity_apply _ (measurable_swap hs'), withDensity_apply _ hs']
    have := (Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))).setLIntegral_comp_preimage
      hs' hm'
    simp only [hs] at this
    exact this
  conv_lhs => rw [← hsw]
  rw [Measure.map_map measurable_snd measurable_swap]
  rfl

lemma circular_copula {p : ℝ} (hp : 1 < p) : IsCopula (circular p) :=
  copula_of (f_meas p) (fun _ => densityPlus_nonneg hp _ _) (f_swap p) (fun _ h h' => f_marg hp h h')
    (fun _ h => f_zero hp h)

/-! ### The logarithmic potential of the radial bump -/

/-- The Euclidean distance. -/
noncomputable def dd (v w : ℝ × ℝ) : ℝ := √((v.1 - w.1) ^ 2 + (v.2 - w.2) ^ 2)

noncomputable def M (r : ℝ) (w : ℝ × ℝ) : ℝ :=
  if w.1 ^ 2 + w.2 ^ 2 < r ^ 2 then 2 * (w.1 ^ 2 + w.2 ^ 2) - r ^ 2 else 0

noncomputable def g (a s : ℝ) : ℝ := if |s| < 3 then |s| ^ a else 0

lemma g_int {a : ℝ} (ha : -1 < a) (ha0 : a ≠ 0) : Integrable (g a) := by
  have h1 : Integrable ((Ioo (0:ℝ) 3).indicator fun s => s ^ a) := by
    rw [integrable_indicator_iff measurableSet_Ioo]
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).1 (intervalIntegral.intervalIntegrable_rpow' ha)
  have h2 := h1.add h1.comp_neg
  refine h2.congr (ae_of_all _ fun s => ?_)
  simp only [Pi.add_apply, g, indicator, mem_Ioo]
  rcases lt_trichotomy s 0 with h | h | h
  · rw [abs_of_neg h, if_neg (by intro h'; linarith [h'.1]), zero_add]
    simp [h]
  · subst h; simp [zero_rpow ha0]
  · rw [abs_of_pos h, if_neg (c := 0 < -s ∧ -s < 3) (by intro h'; linarith [h'.1]), add_zero]
    simp [h]

lemma g_nonneg (a s : ℝ) : 0 ≤ g a s := by unfold g; split_ifs <;> positivity

lemma dd_ge (v w : ℝ × ℝ) : |v.1 - w.1| ≤ dd v w := by
  rw [dd, ← sqrt_sq_eq_abs]; exact sqrt_le_sqrt (by nlinarith [sq_nonneg (v.2 - w.2)])

lemma abs_log_le {d t : ℝ} (ht : 0 < t) (h : t ≤ d) (hd : d ≤ 2) : |log d| ≤ 4 * t ^ (-(1/4) : ℝ) := by
  have hd0 : 0 < d := ht.trans_le h
  have h1 : d ^ (-(1/4) : ℝ) ≤ t ^ (-(1/4) : ℝ) := rpow_le_rpow_of_nonpos ht h (by norm_num)
  have hp : 0 < d ^ (1/4 : ℝ) := rpow_pos_of_pos hd0 _
  have h2 : |log d| ≤ 4 * d ^ (-(1/4) : ℝ) := by
    rw [rpow_neg hd0.le, ← div_eq_mul_inv, le_div_iff₀ hp]
    rcases le_total d 1 with h3 | h3
    · have := (abs_log_mul_self_rpow_lt d (1/4) hd0 h3 (by norm_num)).le
      rw [abs_mul, abs_of_pos hp] at this
      norm_num at this ⊢; exact this
    · rw [abs_of_nonneg (log_nonneg h3)]
      have h4 : log d ≤ 1 := by linarith [log_le_sub_one_of_pos hd0]
      have h5 : d ^ (1/4 : ℝ) ≤ 2 := by
        calc d ^ (1/4 : ℝ) ≤ d ^ (1:ℝ) := rpow_le_rpow_of_exponent_le h3 (by norm_num)
          _ ≤ 2 := by simpa using hd
      nlinarith [log_nonneg h3]
  linarith

lemma M_abs {r : ℝ} (hr : |r| ≤ 1) (w : ℝ × ℝ) : |M r w| ≤ 1 := by
  have h2 : r ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg r]
  unfold M; split_ifs with h
  · rw [abs_le]; constructor <;> nlinarith [sq_nonneg w.1, sq_nonneg w.2]
  · simp

lemma M_meas (r : ℝ) : Measurable (M r) := by
  unfold M
  exact Measurable.ite (measurableSet_lt (by fun_prop) measurable_const) (by fun_prop) measurable_const

lemma M_supp {r : ℝ} (hr : 0 < r) {w : ℝ × ℝ} (h : ¬ (|w.1| < r ∧ |w.2| < r)) : M r w = 0 := by
  rw [M, if_neg]
  intro h'
  refine h ⟨abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg w.2]) hr.le, abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg w.1]) hr.le⟩

lemma dd_meas (v : ℝ × ℝ) : Measurable (dd v) := by unfold dd; fun_prop

lemma box_int : Integrable ((Icc (-1:ℝ) 1).indicator (1 : ℝ → ℝ)) :=
  (integrable_indicator_iff measurableSet_Icc).2 (continuous_one.integrableOn_Icc)

lemma ae_ne (x : ℝ) : ∀ᵐ w : ℝ × ℝ, w.1 ≠ x :=
  (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))).ae (Measure.ae_ne volume x)

/-- Functions supported in the unit box times the logarithm of the distance are integrable. -/
lemma log_int {m : ℝ × ℝ → ℝ} (hm : Measurable m) (hb : ∀ w, |m w| ≤ 1)
    (hs : ∀ w : ℝ × ℝ, ¬ (|w.1| ≤ 1 ∧ |w.2| ≤ 1) → m w = 0) {z : ℝ × ℝ} (hz : ∀ w, m w ≠ 0 → dd z w ≤ 2) :
    Integrable fun w => m w * log (dd z w) := by
  have hdom : Integrable fun w : ℝ × ℝ => (4 * g (-(1/4)) (z.1 - w.1)) * (Icc (-1:ℝ) 1).indicator (1 : ℝ → ℝ) w.2 :=
    (((g_int (by norm_num) (by norm_num)).comp_sub_left z.1).const_mul 4).mul_prod box_int
  refine hdom.mono' (hm.mul (measurable_log.comp (dd_meas z))).aestronglyMeasurable ?_
  filter_upwards [ae_ne z.1] with w hw
  have hi0 : 0 ≤ (Icc (-1:ℝ) 1).indicator (1 : ℝ → ℝ) w.2 := indicator_nonneg (by simp) _
  have hg := g_nonneg (-(1/4)) (z.1 - w.1)
  by_cases h : m w = 0
  · rw [h, zero_mul, norm_zero]; positivity
  have hbox : |w.1| ≤ 1 ∧ |w.2| ≤ 1 := by by_contra h'; exact h (hs w h')
  have hd := hz w h
  have ht : 0 < |z.1 - w.1| := abs_pos.2 (sub_ne_zero.2 (Ne.symm hw))
  have hl := abs_log_le ht (dd_ge z w) hd
  rw [indicator_of_mem (show w.2 ∈ Icc (-1:ℝ) 1 from abs_le.1 hbox.2), Pi.one_apply, mul_one, g,
    if_pos (by linarith [dd_ge z w]), norm_mul, norm_eq_abs, norm_eq_abs]
  calc |m w| * |log (dd z w)| ≤ 1 * |log (dd z w)| := by gcongr; exact hb w
    _ ≤ _ := by rw [one_mul]; exact hl

lemma log_max {s t : ℝ} (hs : 0 < s) (ht : 0 ≤ t) : log s + log⁺ (s⁻¹ * t) = log (max s t) := by
  rcases le_total t s with h | h
  · rw [max_eq_left h, (posLog_eq_zero_iff _).2, add_zero]
    rw [abs_of_nonneg (by positivity), inv_mul_le_iff₀ hs]; simpa using h
  · have h0 : 0 < t := hs.trans_le h
    rw [max_eq_right h, posLog_eq_log, log_mul (by positivity) h0.ne', log_inv]; · ring
    rw [abs_of_nonneg (by positivity), le_inv_mul_iff₀ hs]; simpa using h

lemma radial {r t : ℝ} (hr : 0 < r) (ht : 0 ≤ t) :
    ∫ s in (0:ℝ)..r, (s * (2 * s ^ 2 - r ^ 2)) * log (max s t) = (max (r ^ 2 - t ^ 2) 0) ^ 2 / 8 := by
  have A : ∀ c, c ≤ t → 0 ≤ c → ∫ s in (0:ℝ)..c, (s * (2 * s ^ 2 - r ^ 2)) * log (max s t) =
      (c ^ 4 - r ^ 2 * c ^ 2) / 2 * log t := by
    intro c hc hc0
    have : ∫ s in (0:ℝ)..c, (s * (2 * s ^ 2 - r ^ 2)) * log (max s t) =
        ∫ s in (0:ℝ)..c, (s * (2 * s ^ 2 - r ^ 2)) * log t := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le hc0] at hs
      simp only [max_eq_right (hs.2.trans hc)]
    rw [this, intervalIntegral.integral_mul_const]
    congr 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => (s ^ 4 - r ^ 2 * s ^ 2) / 2)]
    · ring
    · intro s _
      have := (((hasDerivAt_pow 4 s).sub ((hasDerivAt_pow 2 s).const_mul (r ^ 2))).div_const 2)
      convert! this using 1; push_cast; ring
    · exact (by fun_prop : Continuous fun s : ℝ => s * (2 * s ^ 2 - r ^ 2)).intervalIntegrable _ _
  rcases le_total r t with h | h
  · rw [A r h hr.le, max_eq_right (by nlinarith)]; ring
  · have hc2 : Continuous fun s : ℝ => (2 * s ^ 2 - r ^ 2) * (s * log s) :=
      (by fun_prop : Continuous fun s : ℝ => (2 * s ^ 2 - r ^ 2)).mul continuous_mul_log
    have hi2 : IntervalIntegrable (fun s => (s * (2 * s ^ 2 - r ^ 2)) * log (max s t)) volume t r := by
      refine (hc2.intervalIntegrable t r).congr fun s hs => ?_
      rw [uIoc_of_le h] at hs
      simp only [max_eq_left hs.1.le]; ring
    have hi1 : IntervalIntegrable (fun s => (s * (2 * s ^ 2 - r ^ 2)) * log (max s t)) volume 0 t := by
      refine ((by fun_prop : Continuous fun s : ℝ => (s * (2 * s ^ 2 - r ^ 2)) * log t).intervalIntegrable 0 t).congr
        fun s hs => ?_
      rw [uIoc_of_le ht] at hs
      simp only [max_eq_right hs.2]
    have B : ∫ s in t..r, (s * (2 * s ^ 2 - r ^ 2)) * log (max s t) =
        r ^ 4 / 8 - ((t ^ 4 - r ^ 2 * t ^ 2) / 2 * log t + (r ^ 2 * t ^ 2 / 4 - t ^ 4 / 8)) := by
      have : ∫ s in t..r, (s * (2 * s ^ 2 - r ^ 2)) * log (max s t) = ∫ s in t..r, (2 * s ^ 2 - r ^ 2) * (s * log s) := by
        refine intervalIntegral.integral_congr fun s hs => ?_
        rw [uIcc_of_le h] at hs
        simp only [max_eq_left hs.1]; ring
      rw [this, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
        (f := fun s => (s ^ 3 - r ^ 2 * s) / 2 * (s * log s) + (r ^ 2 * s ^ 2 / 4 - s ^ 4 / 8)) h]
      · ring
      · exact (((by fun_prop : Continuous fun s : ℝ => (s ^ 3 - r ^ 2 * s) / 2).mul continuous_mul_log).add
          (by fun_prop)).continuousOn
      · intro s hs
        have hs0 : s ≠ 0 := (ht.trans_lt hs.1).ne'
        have h1 := (((hasDerivAt_pow 3 s).sub ((hasDerivAt_id s).const_mul (r ^ 2))).div_const 2).mul (hasDerivAt_mul_log hs0)
        have h2 := (((hasDerivAt_pow 2 s).const_mul (r ^ 2)).div_const 4).sub ((hasDerivAt_pow 4 s).div_const 8)
        convert! h1.add h2 using 1
        simp only [Pi.sub_apply, id]
        push_cast; ring
      · exact hc2.intervalIntegrable _ _
    rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2, A t le_rfl ht, B, max_eq_left (by nlinarith)]
    ring

lemma angular {s : ℝ} (hs : 0 < s) (z : ℝ × ℝ) :
    ∫ θ in Ioo (-π) π, log (dd z (s * cos θ, s * sin θ)) = 2 * π * log (max s (√(z.1 ^ 2 + z.2 ^ 2))) := by
  have h := circleAverage_log_norm_sub_const_eq_log_radius_add_posLog (a := (⟨z.1, z.2⟩ : ℂ)) (c := 0) hs.ne'
  rw [zero_sub, norm_neg, show ‖(⟨z.1, z.2⟩ : ℂ)‖ = √(z.1 ^ 2 + z.2 ^ 2) by
    rw [Complex.norm_def, Complex.normSq_mk]; ring_nf, log_max hs (sqrt_nonneg _), circleAverage_def, smul_eq_mul] at h
  have hper : Function.Periodic (fun θ => log (dd z (s * cos θ, s * sin θ))) (2 * π) := by
    intro θ; simp [cos_add_two_pi, sin_add_two_pi]
  have h2 := hper.intervalIntegral_add_eq (-π) 0
  rw [show -π + 2 * π = π by ring, zero_add] at h2
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith [pi_pos]), h2, ← h,
    ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  simp only [dd]
  congr 1
  rw [Complex.norm_def, Complex.normSq_apply]
  congr 1
  simp [circleMap, Complex.exp_re, Complex.exp_im]
  ring

noncomputable def Pot (r : ℝ) (z : ℝ × ℝ) : ℝ := π / 4 * (max (r ^ 2 - (z.1 ^ 2 + z.2 ^ 2)) 0) ^ 2

lemma potential {r : ℝ} (hr : 0 < r) {z : ℝ × ℝ} (hI : Integrable fun w => M r w * log (dd z w)) :
    ∫ w, M r w * log (dd z w) = Pot r z := by
  rw [← integral_comp_polarCoord_symm]
  have hMp : ∀ p : ℝ × ℝ, M r (polarCoord.symm p) = if p.1 ^ 2 < r ^ 2 then 2 * p.1 ^ 2 - r ^ 2 else 0 := by
    intro p
    have : (p.1 * cos p.2) ^ 2 + (p.1 * sin p.2) ^ 2 = p.1 ^ 2 := by
      have := sin_sq_add_cos_sq p.2; linear_combination p.1 ^ 2 * this
    simp only [M, polarCoord_symm_apply, this]
  have hIp : IntegrableOn (fun p : ℝ × ℝ => p.1 • (M r (polarCoord.symm p) * log (dd z (polarCoord.symm p))))
      polarCoord.target := by
    have h1 := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume polarCoord.open_target.measurableSet
      (fun p _ => (hasFDerivAt_polarCoord_symm p).hasFDerivWithinAt) polarCoord.symm.injOn
      (fun w => M r w * log (dd z w))).1 hI.integrableOn
    refine h1.congr_fun (fun p hp => ?_) polarCoord.open_target.measurableSet
    simp only [det_fderivPolarCoordSymm]
    rw [abs_of_pos hp.1]
  rw [polarCoord_target] at hIp ⊢
  rw [Measure.volume_eq_prod, setIntegral_prod _ hIp]
  have hin : ∀ s ∈ Ioi (0:ℝ), ∫ θ in Ioo (-π) π, (s, θ).1 • (M r (polarCoord.symm (s, θ)) * log (dd z (polarCoord.symm (s, θ))))
      = (Ioo 0 r).indicator (fun s => 2 * π * ((s * (2 * s ^ 2 - r ^ 2)) * log (max s (√(z.1 ^ 2 + z.2 ^ 2))))) s := by
    intro s hs
    have hs0 : (0:ℝ) < s := hs
    have hc : s ^ 2 < r ^ 2 ↔ s < r := by rw [sq_lt_sq₀ hs0.le hr.le]
    simp only [hMp, smul_eq_mul, hc, indicator, mem_Ioo, hs0, true_and]
    split_ifs with h
    · simp only [← mul_assoc]
      rw [integral_const_mul]
      simp only [polarCoord_symm_apply]
      rw [angular hs0]; ring
    · simp
  rw [setIntegral_congr_fun measurableSet_Ioi hin, setIntegral_indicator measurableSet_Ioo,
    inter_eq_right.2 (fun x hx => hx.1), integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hr.le, radial hr (sqrt_nonneg _), sq_sqrt (by positivity), Pot]
  ring

/-! ### Mixed second differences of the density -/

lemma f_eq {p : ℝ} (hp : 2 ≤ p) {v : ℝ × ℝ} (h1 : 1/8 ≤ 2 * v.1 - 1) (h1' : 2 * v.1 - 1 ≤ 5/8) (h2 : 1/8 ≤ 2 * v.2 - 1)
    (h2' : 2 * v.2 - 1 ≤ 5/8) :
    f p v = (kc p)⁻¹ * (1 - (2 * v.1 - 1) ^ p - (2 * v.2 - 1) ^ p) ^ (-(1 / p)) ∧
      0 < 1 - (2 * v.1 - 1) ^ p - (2 * v.2 - 1) ^ p := by
  have hq : ∀ x : ℝ, 1/8 ≤ x → x ≤ 5/8 → x ^ p ≤ 25/64 := by
    intro x h h'
    calc x ^ p ≤ x ^ (2:ℝ) := rpow_le_rpow_of_exponent_ge (by linarith) (by linarith) hp
      _ = x ^ 2 := by norm_cast
      _ ≤ 25/64 := by nlinarith
  have e1 := hq _ h1 h1'
  have e2 := hq _ h2 h2'
  have hpos : 0 < 1 - (2 * v.1 - 1) ^ p - (2 * v.2 - 1) ^ p := by linarith
  refine ⟨?_, hpos⟩
  rw [f, densityPlus, abs_of_pos (by linarith : 0 < 2 * v.1 - 1), abs_of_pos (by linarith : 0 < 2 * v.2 - 1),
    if_pos (by linarith), rpow_neg hpos.le, ← kc, one_div, mul_inv]

lemma f_lb {p : ℝ} (hp : 2 ≤ p) {v : ℝ × ℝ} (h1 : 1/8 ≤ 2 * v.1 - 1) (h1' : 2 * v.1 - 1 ≤ 5/8) (h2 : 1/8 ≤ 2 * v.2 - 1)
    (h2' : 2 * v.2 - 1 ≤ 5/8) : (kc p)⁻¹ ≤ f p v := by
  obtain ⟨h, hpos⟩ := f_eq hp h1 h1' h2 h2'
  rw [h]
  have hk := inv_pos.2 (kc_pos (by linarith : 1 < p))
  refine le_mul_of_one_le_right hk.le (one_le_rpow_of_pos_of_le_one_of_nonpos hpos ?_ ?_)
  · have := rpow_nonneg (by linarith : 0 ≤ 2 * v.1 - 1) p
    have := rpow_nonneg (by linarith : 0 ≤ 2 * v.2 - 1) p
    linarith
  · have : 0 < 1 / p := by positivity
    linarith

lemma mixed {q a b c d : ℝ} (hq : 0 < q) (ha : 0 < a) (hab : a < b) (hac : a < c) (h : a + d = b + c) :
    b ^ (-q) + c ^ (-q) < a ^ (-q) + d ^ (-q) := by
  have hanti : StrictAntiOn (fun z : ℝ => z ^ (-q) - (z + (b - a)) ^ (-q)) (Ioi 0) := by
    have hd : ∀ z ∈ Ioi (0:ℝ), HasDerivAt (fun z : ℝ => z ^ (-q) - (z + (b - a)) ^ (-q))
        (-q * z ^ (-q - 1) - -q * (z + (b - a)) ^ (-q - 1)) z := by
      intro z hz
      have hz0 : (0:ℝ) < z := hz
      have h1 := hasDerivAt_rpow_const (x := z) (p := -q) (Or.inl hz0.ne')
      have h2 := (hasDerivAt_rpow_const (x := z + (b - a)) (p := -q) (Or.inl (by linarith))).comp_add_const z (b - a)
      exact h1.sub h2
    refine strictAntiOn_of_deriv_neg (convex_Ioi 0) (fun z hz => (hd z hz).continuousAt.continuousWithinAt) ?_
    intro z hz
    rw [interior_Ioi] at hz
    rw [(hd z hz).deriv]
    have hz0 : (0:ℝ) < z := hz
    have := rpow_lt_rpow_of_neg hz0 (by linarith : z < z + (b - a)) (by linarith : -q - 1 < 0)
    nlinarith
  have h3 := hanti (show a ∈ Ioi 0 from ha) (show c ∈ Ioi 0 from ha.trans hac) hac
  simp only at h3
  rw [show a + (b - a) = b by ring, show c + (b - a) = d by linarith] at h3
  linarith

noncomputable def Dm (p : ℝ) (u : ℝ × ℝ) : ℝ :=
  f p (u + (3/4, 3/4)) - f p (u + (3/4, 5/8)) - f p (u + (5/8, 3/4)) + f p (u + (5/8, 5/8))

noncomputable def E0 (x y : ℝ) (q : ℝ × ℝ × ℝ) : ℝ :=
  (kc q.1)⁻¹ * (1 - (2 * (q.2.1 + x) - 1) ^ q.1 - (2 * (q.2.2 + y) - 1) ^ q.1) ^ (-(1 / q.1))

lemma kc_cont {p : ℝ} (hp : 1 < p) : ContinuousAt kc p := by
  have h0 : 0 < 1 / p := by positivity
  have h1 : 1 / p < 1 := by rw [div_lt_one (by linarith)]; exact hp
  have hc : ∀ s : ℝ, 0 < s → ContinuousAt Gamma s := fun s hs =>
    (differentiableAt_Gamma fun m => by have : (0:ℝ) ≤ m := by positivity
                                        linarith).continuousAt
  have hi : ContinuousAt (fun p : ℝ => 1 / p) p := continuousAt_const.div continuousAt_id (by linarith)
  have a1 : ContinuousAt (fun p : ℝ => Gamma (1 - 1 / p)) p :=
    ContinuousAt.comp (f := fun p : ℝ => 1 - 1 / p) (hc _ (by linarith)) (continuousAt_const.sub hi)
  have a2 : ContinuousAt (fun p : ℝ => Gamma (1 + 1 / p)) p :=
    ContinuousAt.comp (f := fun p : ℝ => 1 + 1 / p) (hc _ (by linarith)) (continuousAt_const.add hi)
  exact a1.mul a2

lemma E0_cont {x y : ℝ} (hx : x = 3/4 ∨ x = 5/8) (hy : y = 3/4 ∨ y = 5/8) :
    ContinuousOn (E0 x y) (Icc 2 3 ×ˢ Icc (-(1/16)) (1/16) ×ˢ Icc (-(1/16)) (1/16)) := by
  rintro ⟨p, a, b⟩ ⟨hp, ha, hb⟩
  simp only [mem_Icc] at hp ha hb
  have h1 : 1/8 ≤ 2 * (a + x) - 1 ∧ 2 * (a + x) - 1 ≤ 5/8 := by rcases hx with rfl | rfl <;> constructor <;> linarith
  have h2 : 1/8 ≤ 2 * (b + y) - 1 ∧ 2 * (b + y) - 1 ≤ 5/8 := by rcases hy with rfl | rfl <;> constructor <;> linarith
  have hpos := (f_eq hp.1 (v := (a + x, b + y)) h1.1 h1.2 h2.1 h2.2).2
  simp only at hpos
  refine ContinuousAt.continuousWithinAt ?_
  have hp' : ContinuousAt (fun q : ℝ × ℝ × ℝ => q.1) (p, a, b) := continuousAt_fst
  unfold E0
  refine ContinuousAt.mul ?_ (ContinuousAt.rpow ?_ ?_ (Or.inl hpos.ne'))
  · exact ContinuousAt.inv₀ (ContinuousAt.comp (g := kc) (f := fun q : ℝ × ℝ × ℝ => q.1) (kc_cont (by linarith)) hp')
      (kc_pos (by linarith)).ne'
  · refine (continuousAt_const.sub (ContinuousAt.rpow (by fun_prop) hp' (Or.inl ?_))).sub
      (ContinuousAt.rpow (by fun_prop) hp' (Or.inl ?_))
    · simp only; linarith
    · simp only; linarith
  · exact (continuousAt_const.div hp' (by simp only; linarith)).neg

lemma D_lb : ∃ κ : ℝ, 0 < κ ∧ ∀ p, 2 ≤ p → p ≤ 3 → ∀ u : ℝ × ℝ, |u.1| ≤ 1/16 → |u.2| ≤ 1/16 → κ ≤ Dm p u := by
  set K : Set (ℝ × ℝ × ℝ) := Icc 2 3 ×ˢ Icc (-(1/16)) (1/16) ×ˢ Icc (-(1/16)) (1/16) with hK
  have hKc : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hKne : K.Nonempty := ⟨(2, 0, 0), by simp [hK]; norm_num⟩
  let F : ℝ × ℝ × ℝ → ℝ := fun q => E0 (3/4) (3/4) q - E0 (3/4) (5/8) q - E0 (5/8) (3/4) q + E0 (5/8) (5/8) q
  have hF : ContinuousOn F K := (((E0_cont (.inl rfl) (.inl rfl)).sub (E0_cont (.inl rfl) (.inr rfl))).sub
    (E0_cont (.inr rfl) (.inl rfl))).add (E0_cont (.inr rfl) (.inr rfl))
  obtain ⟨q, hq, hmin⟩ := hKc.exists_isMinOn hKne hF
  have hpos : ∀ q ∈ K, 0 < F q := by
    rintro ⟨p, a, b⟩ ⟨hp, ha, hb⟩
    simp only [mem_Icc] at hp ha hb
    have hk := inv_pos.2 (kc_pos (by linarith : 1 < p))
    have h11 := (f_eq hp.1 (v := (a + 3/4, b + 3/4)) (by simp only; linarith) (by simp only; linarith)
      (by simp only; linarith) (by simp only; linarith)).2
    simp only at h11
    have l1 := rpow_lt_rpow (by linarith : 0 ≤ 2 * (a + 5/8) - 1) (by linarith : 2 * (a + 5/8) - 1 < 2 * (a + 3/4) - 1)
      (by linarith : 0 < p)
    have l2 := rpow_lt_rpow (by linarith : 0 ≤ 2 * (b + 5/8) - 1) (by linarith : 2 * (b + 5/8) - 1 < 2 * (b + 3/4) - 1)
      (by linarith : 0 < p)
    have hm := mixed (q := 1 / p) (a := 1 - (2 * (a + 3/4) - 1) ^ p - (2 * (b + 3/4) - 1) ^ p)
      (b := 1 - (2 * (a + 3/4) - 1) ^ p - (2 * (b + 5/8) - 1) ^ p)
      (c := 1 - (2 * (a + 5/8) - 1) ^ p - (2 * (b + 3/4) - 1) ^ p)
      (d := 1 - (2 * (a + 5/8) - 1) ^ p - (2 * (b + 5/8) - 1) ^ p)
      (by have : 0 < p := by linarith
          positivity) h11 (by linarith) (by linarith) (by ring)
    simp only [F, E0]
    nlinarith [mul_lt_mul_of_pos_left hm hk]
  refine ⟨F q, hpos q hq, fun p hp hp' u h1 h2 => ?_⟩
  rw [abs_le] at h1 h2
  have h := hmin (show (p, u.1, u.2) ∈ K from ⟨⟨hp, hp'⟩, ⟨h1.1, h1.2⟩, ⟨h2.1, h2.2⟩⟩)
  refine le_trans h (le_of_eq ?_)
  simp only [F, E0, Dm]
  rw [(f_eq hp (v := u + (3/4, 3/4)) ?_ ?_ ?_ ?_).1, (f_eq hp (v := u + (3/4, 5/8)) ?_ ?_ ?_ ?_).1,
    (f_eq hp (v := u + (5/8, 3/4)) ?_ ?_ ?_ ?_).1, (f_eq hp (v := u + (5/8, 5/8)) ?_ ?_ ?_ ?_).1]
  · simp only [Prod.fst_add, Prod.snd_add]
  all_goals simp only [Prod.fst_add, Prod.snd_add]; linarith [h1.1, h1.2, h2.1, h2.2]

/-! ### The perturbation -/

lemma int3 {α : Type} [MeasurableSpace α] {μ : Measure α} {a b c : α → ℝ} (ha : Integrable a μ) (hb : Integrable b μ)
    (hc : Integrable c μ) : ∫ x, (a x - b x - c x) ∂μ = (∫ x, a x ∂μ) - (∫ x, b x ∂μ) - ∫ x, c x ∂μ := by
  rw [← integral_sub ha hb]; exact integral_sub (ha.sub hb) hc

lemma int4 {α : Type} [MeasurableSpace α] {μ : Measure α} {a b c d : α → ℝ} (ha : Integrable a μ) (hb : Integrable b μ)
    (hc : Integrable c μ) (hd : Integrable d μ) :
    ∫ x, (a x - b x - c x + d x) ∂μ = (∫ x, a x ∂μ) - (∫ x, b x ∂μ) - (∫ x, c x ∂μ) + ∫ x, d x ∂μ := by
  rw [← int3 ha hb hc]; exact integral_add ((ha.sub hb).sub hc) hd

/-- The unit square. -/
def Q : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 1

/-- The admissible centres. -/
def Ctr (a : ℝ × ℝ) : Prop := (5/8 ≤ a.1 ∧ a.1 ≤ 3/4) ∧ (5/8 ≤ a.2 ∧ a.2 ≤ 3/4)

noncomputable def Mt (a v : ℝ × ℝ) : ℝ := M (1/16) (v - a)

lemma Mt_meas (a : ℝ × ℝ) : Measurable (Mt a) := (M_meas _).comp (measurable_id.sub_const a)

lemma Mt_abs (a v : ℝ × ℝ) : |Mt a v| ≤ 1 := M_abs (by norm_num [abs_of_pos]) _

lemma Mt_supp {a v : ℝ × ℝ} (h : Mt a v ≠ 0) : |v.1 - a.1| < 1/16 ∧ |v.2 - a.2| < 1/16 := by
  by_contra h'; exact h (M_supp (by norm_num) h')

lemma Mt_Q {a v : ℝ × ℝ} (ha : Ctr a) (h : v ∉ Q) : Mt a v = 0 := by
  by_contra h'
  obtain ⟨h1, h2⟩ := Mt_supp h'
  rw [abs_lt] at h1 h2
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := ha
  exact h ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

lemma dd_le {v w : ℝ × ℝ} (h1 : |v.1 - w.1| ≤ 5/4) (h2 : |v.2 - w.2| ≤ 5/4) : dd v w ≤ 2 := by
  rw [dd, sqrt_le_left (by norm_num)]
  have := sq_le_sq' (abs_le.1 h1).1 (abs_le.1 h1).2
  have := sq_le_sq' (abs_le.1 h2).1 (abs_le.1 h2).2
  nlinarith

lemma dd_le_Q {v w : ℝ × ℝ} (hv : v ∈ Q) (hw : w ∈ Q) : dd v w ≤ 2 := by
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := hv
  obtain ⟨⟨b1, b2⟩, b3, b4⟩ := hw
  exact dd_le (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith)

lemma Mt_log_int {a v : ℝ × ℝ} (ha : Ctr a) (hv : v ∈ Q) : Integrable fun w => Mt a w * log (dd v w) :=
  log_int (Mt_meas a) (Mt_abs a) (fun w h => Mt_Q ha fun h' => h ⟨by rw [abs_le]; constructor <;> linarith [h'.1.1, h'.1.2],
    by rw [abs_le]; constructor <;> linarith [h'.2.1, h'.2.2]⟩) fun w h => dd_le_Q hv (by by_contra h'; exact h (Mt_Q ha h'))

lemma Mt_pot {a v : ℝ × ℝ} (ha : Ctr a) (hv : v ∈ Q) : ∫ w, Mt a w * log (dd v w) = Pot (1/16) (v - a) := by
  have e : ∀ w, Mt a (w + a) * log (dd v (w + a)) = M (1/16) w * log (dd (v - a) w) := by
    intro w
    have h1 : dd v (w + a) = dd (v - a) w := by
      simp only [dd, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
      congr 1; ring
    rw [Mt, add_sub_cancel_right, h1]
  have h := Mt_log_int ha hv
  have h1 := (h.comp_add_right a).congr (ae_of_all _ e)
  rw [← integral_add_right_eq_self (fun w => Mt a w * log (dd v w)) a]
  exact (integral_congr_ae (ae_of_all _ e)).trans (potential (by norm_num) h1)

lemma Mt_int {a : ℝ × ℝ} (ha : Ctr a) : Integrable (Mt a) := by
  have hQ : Integrable (Q.indicator (1 : ℝ × ℝ → ℝ)) :=
    (integrable_indicator_iff (measurableSet_Icc.prod measurableSet_Icc)).2
      (continuous_one.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc))
  refine hQ.mono' (Mt_meas a).aestronglyMeasurable (ae_of_all _ fun v => ?_)
  by_cases h : v ∈ Q
  · rw [indicator_of_mem h]; exact Mt_abs a v
  · rw [indicator_of_notMem h, Mt_Q ha h]; simp

noncomputable def phi (v : ℝ × ℝ) : ℝ := Mt (3/4, 3/4) v - Mt (3/4, 5/8) v - Mt (5/8, 3/4) v + Mt (5/8, 5/8) v

lemma c11 : Ctr (3/4, 3/4) := by norm_num [Ctr]
lemma c10 : Ctr (3/4, 5/8) := by norm_num [Ctr]
lemma c01 : Ctr (5/8, 3/4) := by norm_num [Ctr]
lemma c00 : Ctr (5/8, 5/8) := by norm_num [Ctr]

lemma phi_meas : Measurable phi := (((Mt_meas _).sub (Mt_meas _)).sub (Mt_meas _)).add (Mt_meas _)

lemma phi_abs (v : ℝ × ℝ) : |phi v| ≤ 4 := by
  have h1 := abs_le.1 (Mt_abs (3/4, 3/4) v)
  have h2 := abs_le.1 (Mt_abs (3/4, 5/8) v)
  have h3 := abs_le.1 (Mt_abs (5/8, 3/4) v)
  have h4 := abs_le.1 (Mt_abs (5/8, 5/8) v)
  rw [phi, abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]

lemma phi_Q {v : ℝ × ℝ} (h : v ∉ Q) : phi v = 0 := by
  rw [phi, Mt_Q c11 h, Mt_Q c10 h, Mt_Q c01 h, Mt_Q c00 h]; simp

lemma phi_int : Integrable phi := (((Mt_int c11).sub (Mt_int c10)).sub (Mt_int c01)).add (Mt_int c00)

lemma phi_supp {v : ℝ × ℝ} (h : phi v ≠ 0) :
    (1/8 ≤ 2 * v.1 - 1 ∧ 2 * v.1 - 1 ≤ 5/8) ∧ (1/8 ≤ 2 * v.2 - 1 ∧ 2 * v.2 - 1 ≤ 5/8) := by
  have key : ∀ a, Ctr a → Mt a v ≠ 0 →
      (1/8 ≤ 2 * v.1 - 1 ∧ 2 * v.1 - 1 ≤ 5/8) ∧ (1/8 ≤ 2 * v.2 - 1 ∧ 2 * v.2 - 1 ≤ 5/8) := by
    intro a ha h'
    obtain ⟨h1, h2⟩ := Mt_supp h'
    rw [abs_lt] at h1 h2
    obtain ⟨⟨a1, a2⟩, a3, a4⟩ := ha
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  by_contra h'
  refine h ?_
  rw [phi, not_imp_comm.1 (key _ c11) h', not_imp_comm.1 (key _ c10) h', not_imp_comm.1 (key _ c01) h',
    not_imp_comm.1 (key _ c00) h']
  simp

lemma Mt_swap (a v : ℝ × ℝ) : Mt a.swap v.swap = Mt a v := by
  simp only [Mt, M, Prod.fst_sub, Prod.snd_sub, Prod.fst_swap, Prod.snd_swap]
  rw [add_comm]

lemma phi_swap (v : ℝ × ℝ) : phi v.swap = phi v := by
  have h1 := Mt_swap (3/4, 3/4) v
  have h2 := Mt_swap (3/4, 5/8) v
  have h3 := Mt_swap (5/8, 3/4) v
  have h4 := Mt_swap (5/8, 5/8) v
  simp only [Prod.swap_prod_mk] at h1 h2 h3 h4
  rw [phi, phi, h1, h2, h3, h4]; ring

lemma Mt_sec_int (a : ℝ × ℝ) (x : ℝ) : Integrable fun y => Mt a (x, y) := by
  have hb : Integrable ((Icc (a.2 - 1) (a.2 + 1)).indicator (1 : ℝ → ℝ)) :=
    (integrable_indicator_iff measurableSet_Icc).2 (continuous_one.integrableOn_Icc)
  refine hb.mono' ((Mt_meas a).comp measurable_prodMk_left).aestronglyMeasurable (ae_of_all _ fun y => ?_)
  by_cases h : Mt a (x, y) = 0
  · rw [h, norm_zero]; exact indicator_nonneg (by simp) _
  · have h2 := abs_lt.1 (Mt_supp h).2
    simp only at h2
    rw [indicator_of_mem (show y ∈ Icc (a.2 - 1) (a.2 + 1) from ⟨by linarith [h2.1], by linarith [h2.2]⟩)]
    exact Mt_abs a _

lemma Mt_sec (x a b b' : ℝ) : ∫ y, Mt (a, b) (x, y) = ∫ y, Mt (a, b') (x, y) := by
  have h : ∀ b, ∫ y, Mt (a, b) (x, y) = ∫ y, M (1/16) (x - a, y) := fun b =>
    integral_sub_right_eq_self (fun y => M (1/16) (x - a, y)) b
  rw [h, h]

lemma phi_sec_int (x : ℝ) : Integrable fun y => phi (x, y) :=
  (((Mt_sec_int _ x).sub (Mt_sec_int _ x)).sub (Mt_sec_int _ x)).add (Mt_sec_int _ x)

lemma phi_sec (x : ℝ) : ∫ y, phi (x, y) = 0 := by
  simp only [phi]
  rw [int4 (Mt_sec_int _ x) (Mt_sec_int _ x) (Mt_sec_int _ x) (Mt_sec_int _ x), Mt_sec x (3/4) (3/4) (5/8), Mt_sec x (5/8) (3/4) (5/8)]
  ring

lemma phi_zero : ∫ v, phi v = 0 := by
  rw [Measure.volume_eq_prod, integral_prod _ phi_int]; simp [phi_sec]

noncomputable def G (v : ℝ × ℝ) : ℝ := Pot (1/16) (v - (3/4, 3/4)) - Pot (1/16) (v - (3/4, 5/8)) -
  Pot (1/16) (v - (5/8, 3/4)) + Pot (1/16) (v - (5/8, 5/8))

lemma phi_log_int {v : ℝ × ℝ} (hv : v ∈ Q) : Integrable fun w => phi w * log (dd v w) := by
  refine ((((Mt_log_int c11 hv).sub (Mt_log_int c10 hv)).sub (Mt_log_int c01 hv)).add (Mt_log_int c00 hv)).congr
    (ae_of_all _ fun w => ?_)
  simp only [phi, Pi.add_apply, Pi.sub_apply]; ring

lemma phi_log {v : ℝ × ℝ} (hv : v ∈ Q) : ∫ w, phi w * log (dd v w) = G v := by
  have i1 := Mt_log_int c11 hv
  have i2 := Mt_log_int c10 hv
  have i3 := Mt_log_int c01 hv
  have i4 := Mt_log_int c00 hv
  rw [G, ← Mt_pot c11 hv, ← Mt_pot c10 hv, ← Mt_pot c01 hv, ← Mt_pot c00 hv, ← int4 i1 i2 i3 i4]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  simp only [phi]; ring

/-! ### The kernel for small exponents -/

lemma exp_err {x : ℝ} (hx : x ≤ 1) : |exp x - 1 - x| ≤ x ^ 2 := by
  by_cases h : |x| ≤ 1
  · exact abs_exp_sub_one_sub_id_le h
  · have h1 : x < -1 := by
      by_contra h'; exact h (abs_le.2 ⟨by linarith, hx⟩)
    have := exp_pos x
    have h2 := add_one_le_exp x
    rw [abs_of_nonneg (by linarith)]
    have : exp x ≤ 1 := exp_le_one_iff.2 (by linarith)
    nlinarith

lemma kern_err {β d t : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1) (ht : 0 < t) (h : t ≤ d) (hd : d ≤ 2) :
    |d ^ β - 1 - β * log d| ≤ 16 * β ^ 2 * t ^ (-(1/2) : ℝ) := by
  have hd0 : 0 < d := ht.trans_le h
  have hl : log d ≤ 1 := by linarith [log_le_sub_one_of_pos hd0]
  have h1 := exp_err (x := β * log d) (by nlinarith)
  have h2 := abs_log_le ht h hd
  rw [rpow_def_of_pos hd0, mul_comm (log d)]
  refine h1.trans ?_
  have h3 : (log d) ^ 2 ≤ 16 * t ^ (-(1/2) : ℝ) := by
    rw [← sq_abs]
    calc |log d| ^ 2 ≤ (4 * t ^ (-(1/4) : ℝ)) ^ 2 := by gcongr
      _ = 16 * (t ^ (-(1/4) : ℝ) * t ^ (-(1/4) : ℝ)) := by ring
      _ = _ := by rw [← rpow_add ht]; norm_num
  rw [mul_pow]
  nlinarith [sq_nonneg β]

noncomputable def Cg : ℝ := ∫ s, g (-(1/2)) s

lemma Cg_nonneg : 0 ≤ Cg := integral_nonneg fun s => g_nonneg _ s

lemma dd_nonneg (v w : ℝ × ℝ) : 0 ≤ dd v w := sqrt_nonneg _

lemma K_le {β : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1) {v w : ℝ × ℝ} (hv : v ∈ Q) (hw : w ∈ Q) : dd v w ^ β ≤ 2 := by
  have h := dd_le_Q hv hw
  rcases le_total (dd v w) 1 with h1 | h1
  · linarith [rpow_le_one (dd_nonneg v w) h1 hβ.le]
  · calc dd v w ^ β ≤ dd v w ^ (1:ℝ) := rpow_le_rpow_of_exponent_le h1 hβ1
      _ ≤ 2 := by simpa using h

lemma dd_meas2 : Measurable fun q : (ℝ × ℝ) × (ℝ × ℝ) => dd q.1 q.2 := by unfold dd; fun_prop

lemma prod_int {β : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1) {F H : ℝ × ℝ → ℝ} (hF : Integrable F) (hH : Integrable H)
    (hFQ : ∀ v, v ∉ Q → F v = 0) (hHQ : ∀ v, v ∉ Q → H v = 0) :
    Integrable fun q : (ℝ × ℝ) × (ℝ × ℝ) => F q.1 * (H q.2 * dd q.1 q.2 ^ β) := by
  have h := (hF.mul_prod hH).norm.mul_const 2
  refine h.mono' ?_ (ae_of_all _ fun q => ?_)
  · have h1 := (hF.mul_prod hH).aestronglyMeasurable
    have h2 : AEStronglyMeasurable (fun q : (ℝ × ℝ) × (ℝ × ℝ) => dd q.1 q.2 ^ β) :=
      (dd_meas2.pow_const β).aestronglyMeasurable
    refine (h1.mul h2).congr (ae_of_all _ fun q => ?_)
    simp only [Pi.mul_apply]; ring
  · by_cases h1 : q.1 ∈ Q
    · by_cases h2 : q.2 ∈ Q
      · rw [← mul_assoc, norm_mul, norm_eq_abs (dd q.1 q.2 ^ β), abs_of_nonneg (rpow_nonneg (dd_nonneg _ _) _)]
        gcongr; exact K_le hβ hβ1 h1 h2
      · simp [hHQ _ h2]
    · simp [hFQ _ h1]

lemma sec_int {β : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1) {H : ℝ × ℝ → ℝ} (hH : Integrable H)
    (hHQ : ∀ v, v ∉ Q → H v = 0) {v : ℝ × ℝ} (hv : v ∈ Q) : Integrable fun w => H w * dd v w ^ β := by
  refine (hH.norm.mul_const 2).mono' (hH.aestronglyMeasurable.mul
    ((dd_meas v).pow_const β).aestronglyMeasurable) (ae_of_all _ fun w => ?_)
  by_cases h : w ∈ Q
  · rw [norm_mul, norm_eq_abs (dd v w ^ β), abs_of_nonneg (rpow_nonneg (dd_nonneg _ _) _)]
    gcongr; exact K_le hβ hβ1 hv h
  · simp [hHQ _ h]

lemma phi_kern {β : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1) {v : ℝ × ℝ} (hv : v ∈ Q) :
    β * G v - 64 * β ^ 2 * Cg ≤ ∫ w, phi w * dd v w ^ β := by
  have hi1 := sec_int hβ hβ1 phi_int (fun _ h => phi_Q h) hv
  have hi2 := (phi_log_int hv).const_mul β
  have e : ∫ w, (phi w * dd v w ^ β - phi w - β * (phi w * log (dd v w))) = (∫ w, phi w * dd v w ^ β) - β * G v := by
    rw [int3 hi1 phi_int hi2, integral_const_mul, phi_log hv, phi_zero, sub_zero]
  have hb1 : Integrable ((Icc (0:ℝ) 1).indicator (1 : ℝ → ℝ)) :=
    (integrable_indicator_iff measurableSet_Icc).2 (continuous_one.integrableOn_Icc)
  have hdom : Integrable fun w : ℝ × ℝ => (64 * β ^ 2 * g (-(1/2)) (v.1 - w.1)) * (Icc (0:ℝ) 1).indicator (1 : ℝ → ℝ) w.2 :=
    (((g_int (by norm_num) (by norm_num)).comp_sub_left v.1).const_mul (64 * β ^ 2)).mul_prod hb1
  have hv2 : ∫ w : ℝ × ℝ, (64 * β ^ 2 * g (-(1/2)) (v.1 - w.1)) * (Icc (0:ℝ) 1).indicator (1 : ℝ → ℝ) w.2 =
      64 * β ^ 2 * Cg := by
    rw [Measure.volume_eq_prod, integral_prod_mul (fun x => 64 * β ^ 2 * g (-(1/2)) (v.1 - x))
      ((Icc (0:ℝ) 1).indicator (1 : ℝ → ℝ)), integral_const_mul, integral_sub_left_eq_self (g (-(1/2))) volume v.1,
      integral_indicator_one measurableSet_Icc]
    simp [Cg]
  have hn := norm_integral_le_of_norm_le (f := fun w => phi w * dd v w ^ β - phi w - β * (phi w * log (dd v w))) hdom (by
    filter_upwards [ae_ne v.1] with w hw
    by_cases h : w ∈ Q
    · have ht : 0 < |v.1 - w.1| := abs_pos.2 (sub_ne_zero.2 (Ne.symm hw))
      have hk := kern_err hβ hβ1 ht (dd_ge v w) (dd_le_Q hv h)
      rw [indicator_of_mem h.2, Pi.one_apply, mul_one, g, if_pos (by linarith [dd_ge v w, dd_le_Q hv h])]
      have : phi w * dd v w ^ β - phi w - β * (phi w * log (dd v w)) = phi w * (dd v w ^ β - 1 - β * log (dd v w)) := by
        ring
      rw [this, norm_mul, norm_eq_abs, norm_eq_abs]
      calc _ ≤ 4 * (16 * β ^ 2 * |v.1 - w.1| ^ (-(1/2) : ℝ)) :=
            mul_le_mul (phi_abs w) hk (abs_nonneg _) (by norm_num)
        _ = _ := by ring
    · rw [phi_Q h]
      have := g_nonneg (-(1/2)) (v.1 - w.1)
      have h0 : 0 ≤ (Icc (0:ℝ) 1).indicator (1 : ℝ → ℝ) w.2 := indicator_nonneg (by simp) _
      simp only [zero_mul, sub_zero, mul_zero, norm_zero]
      positivity)
  rw [hv2, e, norm_eq_abs] at hn
  linarith [(abs_le.1 hn).1]

/-! ### The first order term -/

lemma f_Q {p : ℝ} (hp : 1 < p) {v : ℝ × ℝ} (h : v ∉ Q) : f p v = 0 := by
  by_cases h1 : 0 < v.1 ∧ v.1 < 1
  · rw [← f_swap]
    refine f_zero hp fun h2 => h ⟨⟨h1.1.le, h1.2.le⟩, ⟨h2.1.le, h2.2.le⟩⟩
  · exact f_zero hp h1

lemma f_nonneg {p : ℝ} (hp : 1 < p) (v : ℝ × ℝ) : 0 ≤ f p v := densityPlus_nonneg hp _ _

lemma f_lint {p : ℝ} (hp : 1 < p) : ∫⁻ v, ENNReal.ofReal (f p v) = 1 := by
  have h := congrArg (fun m : Measure ℝ => m univ) (circular_copula hp).1
  simp only [Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ, circular, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, Measure.restrict_apply MeasurableSet.univ, univ_inter, volume_Icc] at h
  simpa [f] using h

lemma f_int {p : ℝ} (hp : 1 < p) : Integrable (f p) := by
  refine ⟨(f_meas p).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ (f_nonneg hp)), f_lint hp]
  exact ENNReal.one_lt_top

lemma f_one {p : ℝ} (hp : 1 < p) : ∫ v, f p v = 1 := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (f_nonneg hp)) (f_meas p).aestronglyMeasurable, f_lint hp]; simp

lemma Pot_cont (r : ℝ) : Continuous (Pot r) := by unfold Pot; fun_prop

lemma Pot_nonneg (r : ℝ) (z : ℝ × ℝ) : 0 ≤ Pot r z := by unfold Pot; positivity

lemma Pot_le (z : ℝ × ℝ) : Pot (1/16) z ≤ 1 := by
  have h1 : max ((1/16 : ℝ) ^ 2 - (z.1 ^ 2 + z.2 ^ 2)) 0 ≤ 1/256 :=
    max_le (by nlinarith [sq_nonneg z.1, sq_nonneg z.2]) (by norm_num)
  have h0 : 0 ≤ max ((1/16 : ℝ) ^ 2 - (z.1 ^ 2 + z.2 ^ 2)) 0 := le_max_right _ _
  have := pi_lt_four
  have := pi_pos
  unfold Pot
  have h2 : (max ((1/16 : ℝ) ^ 2 - (z.1 ^ 2 + z.2 ^ 2)) 0) ^ 2 ≤ 1 := by nlinarith
  nlinarith [sq_nonneg (max ((1/16 : ℝ) ^ 2 - (z.1 ^ 2 + z.2 ^ 2)) 0)]

lemma Pot_supp {z : ℝ × ℝ} (h : ¬ (|z.1| ≤ 1/16 ∧ |z.2| ≤ 1/16)) : Pot (1/16) z = 0 := by
  have : (1/16 : ℝ) ^ 2 - (z.1 ^ 2 + z.2 ^ 2) ≤ 0 := by
    by_contra h'
    push Not at h'
    exact h ⟨abs_le_of_sq_le_sq (by nlinarith [sq_nonneg z.2]) (by norm_num), abs_le_of_sq_le_sq (by nlinarith [sq_nonneg z.1]) (by norm_num)⟩
  rw [Pot, max_eq_right this]; simp

lemma Pot_int : Integrable (Pot (1/16)) := by
  refine (Pot_cont _).integrable_of_hasCompactSupport
    (HasCompactSupport.intro ((isCompact_Icc (a := -(1/16:ℝ)) (b := 1/16)).prod (isCompact_Icc (a := -(1/16:ℝ)) (b := 1/16)))
      fun z hz => Pot_supp fun h => hz ⟨abs_le.1 h.1, abs_le.1 h.2⟩)

lemma Pot_pos : 0 < ∫ z, Pot (1/16) z := by
  refine (Pot_cont _).integral_pos_of_hasCompactSupport_nonneg_nonzero
    (HasCompactSupport.intro ((isCompact_Icc (a := -(1/16:ℝ)) (b := 1/16)).prod (isCompact_Icc (a := -(1/16:ℝ)) (b := 1/16)))
      fun z hz => Pot_supp fun h => hz ⟨abs_le.1 h.1, abs_le.1 h.2⟩) (Pot_nonneg _) (x := 0) ?_
  have := pi_pos
  rw [Pot]; norm_num

lemma fPot_int {p : ℝ} (hp : 1 < p) (a : ℝ × ℝ) : Integrable fun v => f p v * Pot (1/16) (v - a) :=
  (f_int hp).mul_bdd (c := 1) ((Pot_cont _).comp (continuous_id.sub continuous_const)).aestronglyMeasurable
    (ae_of_all _ fun v => by rw [norm_eq_abs, abs_of_nonneg (Pot_nonneg _ _)]; exact Pot_le _)

lemma fPot {p : ℝ} (a : ℝ × ℝ) :
    ∫ v, f p v * Pot (1/16) (v - a) = ∫ u, f p (u + a) * Pot (1/16) u := by
  rw [← integral_add_right_eq_self (fun v => f p v * Pot (1/16) (v - a)) a]
  simp only [add_sub_cancel_right]

lemma fPot_int' {p : ℝ} (hp : 1 < p) (a : ℝ × ℝ) : Integrable fun u => f p (u + a) * Pot (1/16) u := by
  have := (fPot_int hp a).comp_add_right a
  simpa only [add_sub_cancel_right] using this

lemma fG_int {p : ℝ} (hp : 1 < p) : Integrable fun v => f p v * G v := by
  refine ((((fPot_int hp (3/4, 3/4)).sub (fPot_int hp (3/4, 5/8))).sub (fPot_int hp (5/8, 3/4))).add
    (fPot_int hp (5/8, 5/8))).congr (ae_of_all _ fun v => ?_)
  simp only [G, Pi.add_apply, Pi.sub_apply]; ring

lemma fG_lb {κ p : ℝ} (hp : 2 ≤ p) (h : ∀ u : ℝ × ℝ, |u.1| ≤ 1/16 → |u.2| ≤ 1/16 → κ ≤ Dm p u) :
    κ * ∫ z, Pot (1/16) z ≤ ∫ v, f p v * G v := by
  have hp1 : 1 < p := by linarith
  have e : ∫ v, f p v * G v = ∫ u, Dm p u * Pot (1/16) u := by
    have h1 := int4 (fPot_int hp1 (3/4, 3/4)) (fPot_int hp1 (3/4, 5/8)) (fPot_int hp1 (5/8, 3/4)) (fPot_int hp1 (5/8, 5/8))
    have h2 := int4 (fPot_int' hp1 (3/4, 3/4)) (fPot_int' hp1 (3/4, 5/8)) (fPot_int' hp1 (5/8, 3/4))
      (fPot_int' hp1 (5/8, 5/8))
    rw [fPot, fPot, fPot, fPot, ← h2] at h1
    calc ∫ v, f p v * G v = _ := integral_congr_ae (ae_of_all _ fun v => by simp only [G]; ring)
      _ = _ := h1
      _ = _ := integral_congr_ae (ae_of_all _ fun v => by simp only [Dm]; ring)
  have hi : Integrable fun u => Dm p u * Pot (1/16) u := by
    refine ((((fPot_int' hp1 (3/4, 3/4)).sub (fPot_int' hp1 (3/4, 5/8))).sub (fPot_int' hp1 (5/8, 3/4))).add
      (fPot_int' hp1 (5/8, 5/8))).congr (ae_of_all _ fun v => ?_)
    simp only [Dm, Pi.add_apply, Pi.sub_apply]; ring
  rw [e, ← integral_const_mul]
  refine integral_mono (Pot_int.const_mul κ) hi fun u => ?_
  by_cases hu : |u.1| ≤ 1/16 ∧ |u.2| ≤ 1/16
  · exact mul_le_mul_of_nonneg_right (h u hu.1 hu.2) (Pot_nonneg _ _)
  · simp only [Pot_supp hu, mul_zero, le_refl]

/-- The bilinear form of the kernel. -/
noncomputable def Bf (β : ℝ) (F H : ℝ × ℝ → ℝ) : ℝ := ∫ v, F v * ∫ w, H w * dd v w ^ β

lemma Bf_int {β : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1) {F H : ℝ × ℝ → ℝ} (hF : Integrable F) (hH : Integrable H)
    (hFQ : ∀ v, v ∉ Q → F v = 0) (hHQ : ∀ v, v ∉ Q → H v = 0) :
    Integrable fun v => F v * ∫ w, H w * dd v w ^ β := by
  have h := (prod_int hβ hβ1 hF hH hFQ hHQ).integral_prod_left
  simpa only [integral_const_mul] using h

lemma dd_comm (v w : ℝ × ℝ) : dd v w = dd w v := by
  simp only [dd]; congr 1; ring

lemma Bf_symm {β : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1) {F H : ℝ × ℝ → ℝ} (hF : Integrable F) (hH : Integrable H)
    (hFQ : ∀ v, v ∉ Q → F v = 0) (hHQ : ∀ v, v ∉ Q → H v = 0) : Bf β F H = Bf β H F := by
  have h := integral_integral_swap (f := fun v w => F v * (H w * dd v w ^ β)) (prod_int hβ hβ1 hF hH hFQ hHQ)
  simp only [integral_const_mul] at h
  rw [Bf, h, Bf]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  simp only
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  simp only [dd_comm v w]; ring

lemma first_order {β κ : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1)
    (h : ∀ u : ℝ × ℝ, |u.1| ≤ 1/16 → |u.2| ≤ 1/16 → κ ≤ Dm (3 - β) u) :
    β * (κ * ∫ z, Pot (1/16) z) - 64 * β ^ 2 * Cg ≤ Bf β (f (3 - β)) phi := by
  have hp1 : 1 < 3 - β := by linarith
  have h1 := fG_lb (by linarith : 2 ≤ 3 - β) h
  have hi := Bf_int hβ hβ1 (f_int hp1) phi_int (fun _ h => f_Q hp1 h) (fun _ h => phi_Q h)
  have h2 : ∫ v, (β * (f (3 - β) v * G v) - (64 * β ^ 2 * Cg) * f (3 - β) v) ≤ Bf β (f (3 - β)) phi := by
    refine integral_mono (((fG_int hp1).const_mul β).sub ((f_int hp1).const_mul _)) hi fun v => ?_
    by_cases hv : v ∈ Q
    · have := mul_le_mul_of_nonneg_left (phi_kern hβ hβ1 hv) (f_nonneg hp1 v)
      simp only
      linarith
    · simp [f_Q hp1 hv]
  rw [integral_sub ((fG_int hp1).const_mul β) ((f_int hp1).const_mul _), integral_const_mul, integral_const_mul, f_one hp1] at h2
  have := mul_le_mul_of_nonneg_left h1 hβ.le
  linarith

/-! ### Conclusion -/

lemma S_eq {β : ℝ} {h : ℝ × ℝ → ℝ} (hm : Measurable h) (h0 : ∀ v, 0 ≤ h v) :
    S β (volume.withDensity fun v => ENNReal.ofReal (h v)) = Bf β h h := by
  have hd : ∀ F : ℝ × ℝ → ℝ, ∫ v, F v ∂(volume.withDensity fun v => ENNReal.ofReal (h v)) = ∫ v, h v * F v := by
    intro F
    rw [integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal (ae_of_all _ fun v => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (h0 _), smul_eq_mul]
  rw [S, hd]
  simp only [hd]
  rfl

lemma Bf_expand {β ε : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1) {F H : ℝ × ℝ → ℝ} (hF : Integrable F) (hH : Integrable H)
    (hFQ : ∀ v, v ∉ Q → F v = 0) (hHQ : ∀ v, v ∉ Q → H v = 0) :
    Bf β (fun v => F v + ε * H v) (fun v => F v + ε * H v) = Bf β F F + 2 * ε * Bf β F H + ε ^ 2 * Bf β H H := by
  have i1 := Bf_int hβ hβ1 hF hF hFQ hFQ
  have i2 := Bf_int hβ hβ1 hF hH hFQ hHQ
  have i3 := Bf_int hβ hβ1 hH hF hHQ hFQ
  have i4 := Bf_int hβ hβ1 hH hH hHQ hHQ
  have e : ∀ v, (F v + ε * H v) * ∫ w, (F w + ε * H w) * dd v w ^ β =
      F v * (∫ w, F w * dd v w ^ β) + ε * (F v * ∫ w, H w * dd v w ^ β) + (ε * (H v * ∫ w, F w * dd v w ^ β) +
        ε ^ 2 * (H v * ∫ w, H w * dd v w ^ β)) := by
    intro v
    by_cases hv : v ∈ Q
    · have : ∫ w, (F w + ε * H w) * dd v w ^ β = (∫ w, F w * dd v w ^ β) + ε * ∫ w, H w * dd v w ^ β := by
        rw [← integral_const_mul, ← integral_add (sec_int hβ hβ1 hF hFQ hv) ((sec_int hβ hβ1 hH hHQ hv).const_mul ε)]
        refine integral_congr_ae (ae_of_all _ fun w => ?_)
        simp only; ring
      rw [this]; ring
    · simp [hFQ v hv, hHQ v hv]
  have hs := Bf_symm hβ hβ1 hH hF hHQ hFQ
  rw [Bf]
  simp only [e]
  have a1 : Integrable fun v => F v * (∫ w, F w * dd v w ^ β) + ε * (F v * ∫ w, H w * dd v w ^ β) :=
    i1.add (i2.const_mul ε)
  have a2 : Integrable fun v => ε * (H v * ∫ w, F w * dd v w ^ β) + ε ^ 2 * (H v * ∫ w, H w * dd v w ^ β) :=
    (i3.const_mul ε).add (i4.const_mul (ε ^ 2))
  rw [integral_add a1 a2, integral_add i1 (i2.const_mul ε), integral_add (i3.const_mul ε) (i4.const_mul (ε ^ 2)),
    integral_const_mul, integral_const_mul, integral_const_mul]
  change Bf β F F + ε * Bf β F H + (ε * Bf β H F + ε ^ 2 * Bf β H H) = _
  rw [hs]; ring

lemma better {β : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1) (hL : 0 < Bf β (f (3 - β)) phi) :
    ∃ C : Measure (ℝ × ℝ), IsCopula C ∧ S β (circular (3 - β)) < S β C := by
  set p := 3 - β with hp
  have hp1 : 1 < p := by linarith
  have hk := inv_pos.2 (kc_pos hp1)
  set L := Bf β (f p) phi
  set B := Bf β phi phi with hB
  let ε : ℝ := min ((kc p)⁻¹ / 4) (L / (|B| + 1))
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  have hε1 : ε ≤ (kc p)⁻¹ / 4 := min_le_left _ _
  have hε2 : ε * (|B| + 1) ≤ L := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  have hm : Measurable fun v => f p v + ε * phi v := (f_meas p).add (phi_meas.const_mul ε)
  have h0 : ∀ v, 0 ≤ f p v + ε * phi v := by
    intro v
    by_cases h : phi v = 0
    · rw [h, mul_zero, add_zero]; exact f_nonneg hp1 v
    · obtain ⟨⟨a1, a2⟩, a3, a4⟩ := phi_supp h
      have h1 := f_lb (by linarith : 2 ≤ p) a1 a2 a3 a4
      have h2 := (abs_le.1 (phi_abs v)).1
      nlinarith
  refine ⟨volume.withDensity fun v => ENNReal.ofReal (f p v + ε * phi v), copula_of hm h0 ?_ ?_ ?_, ?_⟩
  · intro v; simp only [f_swap, phi_swap]
  · intro x hx hx1
    have hfi : Integrable fun y => f p (x, y) :=
      Integrable.of_integral_ne_zero (by rw [f_marg hp1 hx hx1]; exact one_ne_zero)
    rw [integral_add hfi ((phi_sec_int x).const_mul ε), integral_const_mul, phi_sec, f_marg hp1 hx hx1]; simp
  · intro v hv
    have : phi v = 0 := by
      by_contra h
      obtain ⟨⟨a1, a2⟩, -⟩ := phi_supp h
      exact hv ⟨by linarith, by linarith⟩
    rw [f_zero hp1 hv, this]; simp
  · have e1 : S β (circular p) = Bf β (f p) (f p) := S_eq (f_meas p) (f_nonneg hp1)
    rw [e1, S_eq hm h0, Bf_expand hβ hβ1 (f_int hp1) phi_int (fun _ h => f_Q hp1 h) (fun _ h => phi_Q h)]
    change _ < _ + 2 * ε * L + ε ^ 2 * B
    have h1 := neg_abs_le B
    have h2 : 0 < ε * (2 * L + ε * B) := by
      refine mul_pos hε ?_
      have : ε * -|B| ≤ ε * B := mul_le_mul_of_nonneg_left h1 hε.le
      nlinarith
    nlinarith

lemma small : ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, 0 < β → β < β₀ →
    ∃ C : Measure (ℝ × ℝ), IsCopula C ∧ S β (circular (3 - β)) < S β C := by
  obtain ⟨κ, hκ, h⟩ := D_lb
  have hI := Pot_pos
  have hC := Cg_nonneg
  refine ⟨min 1 (κ * (∫ z, Pot (1/16) z) / (64 * Cg + 1)), lt_min one_pos (by positivity), fun β hβ hlt => ?_⟩
  have hβ1 : β < 1 := hlt.trans_le (min_le_left _ _)
  have h2 : β * (64 * Cg + 1) < κ * ∫ z, Pot (1/16) z := (lt_div_iff₀ (by positivity)).1 (hlt.trans_le (min_le_right _ _))
  refine better hβ hβ1.le (lt_of_lt_of_le ?_ (first_order hβ hβ1.le (h (3 - β) (by linarith) (by linarith))))
  nlinarith

end OMA.S_arxiv_2206_10180_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2206_10180_c2.main := by
  refine ⟨fun p hp => OMA.S_arxiv_2206_10180_c2.circular_copula hp, OMA.S_arxiv_2206_10180_c2.small, fun h => ?_⟩
  obtain ⟨β₀, h0, h1⟩ := OMA.S_arxiv_2206_10180_c2.small
  obtain ⟨C, hC, hlt⟩ := h1 (min β₀ 1 / 2) (by positivity) (by have := min_le_left β₀ 1; linarith)
  have := h (min β₀ 1 / 2) (by positivity) (by have := min_le_right β₀ 1; linarith) C hC
  linarith
