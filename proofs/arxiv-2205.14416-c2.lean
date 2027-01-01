import OMAStatements.S_arxiv_2205_14416_c2
import Mathlib

namespace LevyDich

open MeasureTheory OMA.S_arxiv_2205_14416_c2

noncomputable def phi (u x : ℝ) : ℂ :=
  Complex.exp (Complex.I * (u * x : ℝ)) - 1 - Complex.I * (if |x| < 1 then u * x else 0 : ℝ)

lemma nexp (t : ℝ) : ‖Complex.exp (Complex.I * (t : ℝ))‖ = 1 := by
  rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I t

lemma phi_bound (u x : ℝ) : ‖phi u x‖ ≤ (3 * u ^ 2 + 2) * min 1 (x ^ 2) := by
  unfold phi
  by_cases h : |x| < 1
  · have hx : x ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg x]
    rw [if_pos h, min_eq_right hx]
    have hz : ‖Complex.I * ((u * x : ℝ) : ℂ)‖ = |u * x| := by simp
    by_cases h1 : |u * x| ≤ 1
    · have := Complex.norm_exp_sub_one_sub_id_le (x := Complex.I * ((u * x : ℝ) : ℂ)) (by rw [hz]; exact h1)
      rw [hz, sq_abs] at this
      refine this.trans ?_
      nlinarith [sq_nonneg (u * x), sq_nonneg x]
    · push Not at h1
      calc _ ≤ ‖Complex.exp (Complex.I * ((u * x : ℝ) : ℂ))‖ + ‖(1:ℂ)‖ + ‖Complex.I * ((u * x : ℝ) : ℂ)‖ :=
            (norm_sub_le _ _).trans (by gcongr; exact norm_sub_le _ _)
        _ = 2 + |u * x| := by rw [nexp, hz, norm_one]; norm_num
        _ ≤ 3 * |u * x| ^ 2 := by nlinarith
        _ ≤ _ := by rw [sq_abs]; nlinarith [sq_nonneg x]
  · rw [if_neg h]; push Not at h
    have hx : 1 ≤ x ^ 2 := by rw [← sq_abs]; nlinarith
    rw [min_eq_left hx]
    have := norm_sub_le (Complex.exp (Complex.I * ((u * x : ℝ) : ℂ))) 1
    rw [nexp, norm_one] at this
    simp only [Complex.ofReal_zero, mul_zero, sub_zero, mul_one]
    nlinarith [sq_nonneg u]

lemma phi_int {nu : Measure ℝ} (h : IsLevyMeasure nu) (u : ℝ) : Integrable (phi u) nu := by
  refine Integrable.mono' (h.2.const_mul (3 * u ^ 2 + 2)) ?_ (Filter.Eventually.of_forall fun x => phi_bound u x)
  apply Measurable.aestronglyMeasurable
  unfold phi
  have hm : Measurable fun x : ℝ => (if |x| < 1 then u * x else 0 : ℝ) :=
    Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop)) (by fun_prop) measurable_const
  fun_prop

lemma phi_re (u x : ℝ) : (phi u x).re = -(1 - Real.cos (u * x)) := by
  unfold phi
  have h : (Complex.exp (Complex.I * ((u * x : ℝ) : ℂ))).re = Real.cos (u * x) := by
    rw [mul_comm]; exact Complex.exp_ofReal_mul_I_re _
  simp only [Complex.sub_re, h, Complex.one_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im,
    Complex.ofReal_re]
  ring

lemma cos_int {nu : Measure ℝ} (h : IsLevyMeasure nu) (u : ℝ) : Integrable (fun x => 1 - Real.cos (u * x)) nu := by
  have := (phi_int h u).re.neg
  refine this.congr (Filter.Eventually.of_forall fun x => ?_)
  have := phi_re u x
  simp only [Pi.neg_apply, RCLike.re_eq_complex_re, this, neg_neg]

lemma psi_re {nu : Measure ℝ} (h : IsLevyMeasure nu) (g s u : ℝ) :
    (psi g s nu u).re = -(s * u ^ 2 / 2) - ∫ x, (1 - Real.cos (u * x)) ∂nu := by
  have h1 : (∫ x, phi u x ∂nu).re = ∫ x, (phi u x).re ∂nu := (integral_re (phi_int h u)).symm
  have h2 : psi g s nu u = Complex.I * (g * u : ℝ) - (s * u ^ 2 / 2 : ℝ) + ∫ x, phi u x ∂nu := rfl
  rw [h2, Complex.add_re, h1]
  simp only [phi_re, integral_neg, Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im]
  ring

lemma cos_nn (nu : Measure ℝ) (u : ℝ) : 0 ≤ ∫ x, (1 - Real.cos (u * x)) ∂nu :=
  integral_nonneg fun x => by simpa using Real.cos_le_one (u * x)

lemma psi_re_le {nu : Measure ℝ} (h : IsLevyMeasure nu) (g s u : ℝ) : (psi g s nu u).re ≤ -(s * u ^ 2 / 2) := by
  rw [psi_re h]; linarith [cos_nn nu u]

lemma psi_growth {nu : Measure ℝ} (h : IsLevyMeasure nu) (g s : ℝ) (hs : 0 ≤ s) :
    ∃ K, 0 ≤ K ∧ ∀ u, ‖psi g s nu u‖ ≤ K * (1 + u ^ 2) := by
  set m := ∫ x, min 1 (x ^ 2) ∂nu
  have hm : 0 ≤ m := integral_nonneg fun x => le_min zero_le_one (sq_nonneg x)
  refine ⟨|g| + s + 3 * m, by positivity, fun u => ?_⟩
  have h2 : psi g s nu u = Complex.I * (g * u : ℝ) - (s * u ^ 2 / 2 : ℝ) + ∫ x, phi u x ∂nu := rfl
  have h3 : ‖∫ x, phi u x ∂nu‖ ≤ (3 * u ^ 2 + 2) * m := by
    rw [← integral_const_mul]
    exact norm_integral_le_of_norm_le (h.2.const_mul _) (Filter.Eventually.of_forall fun x => phi_bound u x)
  rw [h2]
  calc _ ≤ ‖Complex.I * ((g * u : ℝ) : ℂ)‖ + ‖((s * u ^ 2 / 2 : ℝ) : ℂ)‖ + ‖∫ x, phi u x ∂nu‖ :=
        (norm_add_le _ _).trans (by gcongr; exact norm_sub_le _ _)
    _ ≤ |g| * |u| + s * u ^ 2 / 2 + (3 * u ^ 2 + 2) * m := by
        gcongr
        · simp
        · rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    _ ≤ _ := by
        have h4 : |u| ≤ 1 + u ^ 2 := by rw [← sq_abs]; nlinarith [sq_nonneg (|u| - 1), abs_nonneg u]
        have h5 := mul_le_mul_of_nonneg_left h4 (abs_nonneg g)
        nlinarith [mul_nonneg hs (sq_nonneg u), mul_nonneg hm (sq_nonneg u)]

/-- the resolvent denominator -/
noncomputable def z (p : ℝ → ℂ) (r u : ℝ) : ℂ := 1 + Complex.I * (u * r : ℝ) - p u

lemma z_re (p : ℝ → ℂ) (r u : ℝ) : (z p r u).re = 1 - (p u).re := by simp [z]

lemma g_eq (p : ℝ → ℂ) (r u : ℝ) : (1 / (1 + Complex.I * (u * r : ℝ) - p u)).re = (1 - (p u).re) / ‖z p r u‖ ^ 2 := by
  have : (1 / (1 + Complex.I * (u * r : ℝ) - p u)) = (z p r u)⁻¹ := by rw [one_div]; rfl
  rw [this, Complex.inv_re, z_re, Complex.normSq_eq_norm_sq]

lemma z_norm (p : ℝ → ℂ) (r u : ℝ) : 1 - (p u).re ≤ ‖z p r u‖ := by
  rw [← z_re p r u]; exact Complex.re_le_norm _

lemma g_le_one (p : ℝ → ℂ) (hp : ∀ u, (p u).re ≤ 0) (r u : ℝ) :
    (1 - (p u).re) / ‖z p r u‖ ^ 2 ≤ 1 / (1 - (p u).re) := by
  have h1 := z_norm p r u
  have h2 := hp u
  have h3 : 0 < 1 - (p u).re := by linarith
  rw [div_le_div_iff₀ (by nlinarith) h3]; nlinarith

/-- comparison of `s1` at two drifts when `|psi(u)/u| → ∞` -/
lemma compare (p : ℝ → ℂ) (hp : ∀ u, (p u).re ≤ 0) (hb : ∀ K : ℝ, ∃ U : ℝ, ∀ u, U ≤ |u| → K * |u| ≤ ‖p u‖)
    (R : ℝ) (r0 : ℝ) (h0 : |r0| ≤ R) (hf : s1 p r0 ≠ ⊤) : ∃ M : ENNReal, M ≠ ⊤ ∧ ∀ r, |r| ≤ R → s1 p r ≤ M := by
  obtain ⟨U, hU⟩ := hb (3 * R + 1)
  set W := max U 1
  have hR : 0 ≤ R := (abs_nonneg _).trans h0
  have hpi : ENNReal.ofReal (1 / (2 * Real.pi)) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]; positivity
  have hf' : ∫⁻ u : ℝ, ENNReal.ofReal (1 / (1 + Complex.I * (u * r0 : ℝ) - p u)).re ≠ ⊤ := by
    intro h; apply hf; rw [s1, h, ENNReal.mul_top hpi]
  refine ⟨ENNReal.ofReal (1 / (2 * Real.pi)) * (volume (Set.Icc (-W) W) +
    4 * ∫⁻ u : ℝ, ENNReal.ofReal (1 / (1 + Complex.I * (u * r0 : ℝ) - p u)).re), ?_, fun r hr => ?_⟩
  · refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.2 ⟨?_, ENNReal.mul_ne_top (by norm_num) hf'⟩)
    rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
  · unfold s1
    gcongr
    rw [← lintegral_const_mul' _ _ (by norm_num), ← lintegral_indicator_one measurableSet_Icc]
    refine le_trans (lintegral_mono fun u => ?_) (lintegral_add_left
      (f := (Set.Icc (-W) W).indicator (1 : ℝ → ENNReal)) (measurable_one.indicator measurableSet_Icc) _).le
    by_cases hu : u ∈ Set.Icc (-W) W
    · rw [Set.indicator_of_mem hu]
      refine le_trans ?_ (le_add_right le_rfl)
      rw [Pi.one_apply, ← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [g_eq]
      refine (g_le_one p hp r u).trans ?_
      rw [div_le_one (by linarith [hp u])]; linarith [hp u]
    · refine le_trans ?_ (le_add_left le_rfl)
      have hu' : W ≤ |u| := by
        by_contra hc; push Not at hc; exact hu ⟨(abs_lt.1 hc).1.le, (abs_lt.1 hc).2.le⟩
      have hu1 : 1 ≤ |u| := (le_max_right _ _).trans hu'
      have hu2 := hU u ((le_max_left _ _).trans hu')
      have e4 : (4 : ENNReal) = ENNReal.ofReal 4 := by norm_num
      rw [e4, ← ENNReal.ofReal_mul (by norm_num)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [g_eq, g_eq]
      have a1 : ‖p u‖ ≤ ‖z p r u‖ + 1 + |u| * R := by
        have : p u = -(z p r u) + 1 + Complex.I * ((u * r : ℝ) : ℂ) := by simp only [z]; ring
        calc ‖p u‖ = ‖-(z p r u) + 1 + Complex.I * ((u * r : ℝ) : ℂ)‖ := by rw [← this]
          _ ≤ ‖-(z p r u)‖ + ‖(1:ℂ)‖ + ‖Complex.I * ((u * r : ℝ) : ℂ)‖ :=
              (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
          _ ≤ _ := by
              rw [norm_neg, norm_one]; gcongr
              rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]; gcongr
      have a2 : ‖z p r0 u‖ ≤ ‖z p r u‖ + |u| * (2 * R) := by
        have : z p r0 u = z p r u + Complex.I * ((u * (r0 - r) : ℝ) : ℂ) := by simp only [z]; push_cast; ring
        rw [this]
        refine (norm_add_le _ _).trans ?_
        gcongr
        rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
        gcongr
        exact (abs_sub _ _).trans (by linarith)
      have a3 : ‖z p r0 u‖ ≤ 2 * ‖z p r u‖ := by nlinarith
      have b1 := z_norm p r u
      have b2 := z_norm p r0 u
      have b3 := hp u
      have hz0 : 0 < ‖z p r0 u‖ := by linarith
      rw [← mul_div_assoc, div_le_div_iff₀ (by nlinarith) (by positivity)]
      have : ‖z p r0 u‖ ^ 2 ≤ 4 * ‖z p r u‖ ^ 2 := by nlinarith
      nlinarith

lemma locint_of_bound (p : ℝ → ℂ) (h : ∀ R : ℝ, ∃ M : ENNReal, M ≠ ⊤ ∧ ∀ r, |r| ≤ R → s1 p r ≤ M) :
    LocallyIntegrableS1 p := by
  intro R
  obtain ⟨M, hM, hb⟩ := h R
  have : ∫⁻ r in Set.Icc (-R) R, s1 p r ≤ ∫⁻ r in Set.Icc (-R) R, M :=
    setLIntegral_mono measurable_const fun r hr => hb r (abs_le.2 hr)
  refine ne_top_of_le_ne_top ?_ this
  rw [setLIntegral_const, Real.volume_Icc]
  exact ENNReal.mul_ne_top hM ENNReal.ofReal_ne_top

lemma not_locint (p : ℝ → ℂ) (h : ∀ r, s1 p r = ⊤) : ¬ LocallyIntegrableS1 p := by
  intro hl
  apply hl 1
  simp only [h]
  rw [setLIntegral_const, Real.volume_Icc, ENNReal.top_mul]
  norm_num

lemma partB (p : ℝ → ℂ) (hp : ∀ u, (p u).re ≤ 0) (hb : ∀ K : ℝ, ∃ U : ℝ, ∀ u, U ≤ |u| → K * |u| ≤ ‖p u‖) :
    ((∃ r, s1 p r ≠ ⊤) ↔ ∀ r, s1 p r ≠ ⊤) ∧ ((∀ r, s1 p r ≠ ⊤) ↔ LocallyIntegrableS1 p) ∧
      ((∀ r, s1 p r = ⊤) ∨ LocallyIntegrableS1 p) := by
  have h1 : (∃ r, s1 p r ≠ ⊤) → (∀ r, s1 p r ≠ ⊤) ∧ LocallyIntegrableS1 p := by
    rintro ⟨r0, h0⟩
    have hall : ∀ R : ℝ, ∃ M : ENNReal, M ≠ ⊤ ∧ ∀ r, |r| ≤ R → s1 p r ≤ M := by
      intro R
      obtain ⟨M, hM, h⟩ := compare p hp hb (max R |r0|) r0 (le_max_right _ _) h0
      exact ⟨M, hM, fun r hr => h r (hr.trans (le_max_left _ _))⟩
    refine ⟨fun r => ?_, locint_of_bound p hall⟩
    obtain ⟨M, hM, h⟩ := hall |r|
    exact ne_top_of_le_ne_top hM (h r le_rfl)
  have h2 : (∀ r, s1 p r = ⊤) ∨ ∃ r, s1 p r ≠ ⊤ := by
    by_cases h : ∃ r, s1 p r ≠ ⊤
    · exact Or.inr h
    · push Not at h; exact Or.inl h
  refine ⟨⟨fun h => (h1 h).1, fun h => ⟨0, h 0⟩⟩, ⟨fun h => (h1 ⟨0, h 0⟩).2, fun h => ?_⟩, h2.imp_right fun h => (h1 h).2⟩
  rcases h2 with h3 | h3
  · exact absurd h (not_locint p h3)
  · exact (h1 h3).1

lemma partC (p : ℝ → ℂ) (s : ℝ) (hs : 0 < s) (hp : ∀ u, (p u).re ≤ -(s * u ^ 2 / 2)) :
    (∀ r, s1 p r ≠ ⊤) ∧ LocallyIntegrableS1 p := by
  have hp0 : ∀ u, (p u).re ≤ 0 := fun u => (hp u).trans (by have := mul_nonneg hs.le (sq_nonneg u); linarith)
  have hi : Integrable fun u : ℝ => (1 + 2 / s) * (1 + u ^ 2)⁻¹ := integrable_inv_one_add_sq.const_mul _
  have key : ∀ r, s1 p r ≤ ENNReal.ofReal (1 / (2 * Real.pi)) * ∫⁻ u : ℝ, ENNReal.ofReal ((1 + 2 / s) * (1 + u ^ 2)⁻¹) := by
    intro r
    unfold s1
    gcongr with u
    rw [g_eq]
    refine (g_le_one p hp0 r u).trans ?_
    have h1 := hp u
    have h2 : 0 < 1 + s * u ^ 2 / 2 := by positivity
    calc 1 / (1 - (p u).re) ≤ 1 / (1 + s * u ^ 2 / 2) := one_div_le_one_div_of_le h2 (by linarith)
      _ ≤ _ := by
        rw [← div_eq_mul_inv, div_le_div_iff₀ h2 (by positivity)]
        have : (1 + 2 / s) * (1 + s * u ^ 2 / 2) = 1 + u ^ 2 + (2 / s + s * u ^ 2 / 2) := by field_simp; ring
        rw [this]; have : 0 < 2 / s + s * u ^ 2 / 2 := by positivity
        linarith
  have hM : ENNReal.ofReal (1 / (2 * Real.pi)) * ∫⁻ u : ℝ, ENNReal.ofReal ((1 + 2 / s) * (1 + u ^ 2)⁻¹) ≠ ⊤ := by
    refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_
    rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun u => by positivity)]
    exact ENNReal.ofReal_ne_top
  exact ⟨fun r => ne_top_of_le_ne_top hM (key r), locint_of_bound p fun R => ⟨_, hM, fun r _ => key r⟩⟩

/-- infinite variation forces `∫_1^∞ |Re psi(u)| / u^2 du = ∞` -/
lemma infvar {nu : Measure ℝ} [SigmaFinite nu] (h : IsLevyMeasure nu) (g s : ℝ) (hs : 0 ≤ s) (hv : InfiniteVariation s nu) :
    ∫⁻ u in Set.Ioi (1:ℝ), ENNReal.ofReal (-(psi g s nu u).re / u ^ 2) = ⊤ := by
  by_cases hs0 : s ≠ 0
  · have hsp : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
    have h1 : ∫⁻ u in Set.Ioi (1:ℝ), ENNReal.ofReal (s / 2) ≤
        ∫⁻ u in Set.Ioi (1:ℝ), ENNReal.ofReal (-(psi g s nu u).re / u ^ 2) := by
      refine setLIntegral_mono' measurableSet_Ioi fun u hu => ENNReal.ofReal_le_ofReal ?_
      have hu0 : 0 < u := lt_trans one_pos hu
      rw [le_div_iff₀ (by positivity)]
      linarith [psi_re_le h g s u]
    rw [setLIntegral_const, Real.volume_Ioi, ENNReal.mul_top (by rw [Ne, ENNReal.ofReal_eq_zero, not_le]; positivity)] at h1
    exact top_le_iff.1 h1
  · have hJ := hv.resolve_left hs0
    push Not at hs0
    set c := (1 - Real.cos 1) / 4 with hc
    have hc0 : 0 < c := by have := Real.cos_one_le; rw [hc]; linarith
    have h1 : ∀ u ∈ Set.Ioi (1:ℝ), ENNReal.ofReal (-(psi g s nu u).re / u ^ 2) =
        ∫⁻ x, ENNReal.ofReal ((1 - Real.cos (u * x)) / u ^ 2) ∂nu := by
      intro u hu
      rw [psi_re h, hs0, ← ofReal_integral_eq_lintegral_ofReal ((cos_int h u).div_const _)
        (Filter.Eventually.of_forall fun x => div_nonneg (by simpa using Real.cos_le_one (u * x)) (sq_nonneg u)),
        integral_div]
      congr 2; ring
    rw [setLIntegral_congr_fun measurableSet_Ioi h1, lintegral_lintegral_swap (by
      apply Measurable.aemeasurable; unfold Function.uncurry; fun_prop)]
    have h2 : ∫⁻ x in {x : ℝ | |x| < 1}, ENNReal.ofReal c * ENNReal.ofReal |x| ∂nu ≤
        ∫⁻ x, (∫⁻ u in Set.Ioi (1:ℝ), ENNReal.ofReal ((1 - Real.cos (u * x)) / u ^ 2)) ∂nu := by
      refine le_trans (setLIntegral_mono' (measurableSet_lt (by fun_prop) (by fun_prop)) fun x hx => ?_)
        (setLIntegral_le_lintegral _ _)
      have hx1 : |x| < 1 := hx
      by_cases hx0 : x = 0
      · rw [hx0]; simp
      have hxp : 0 < |x| := abs_pos.2 hx0
      have h3 : ∫⁻ u in Set.Ioo (1 / |x|) (2 / |x|), ENNReal.ofReal (c * |x| ^ 2) ≤
          ∫⁻ u in Set.Ioi (1:ℝ), ENNReal.ofReal ((1 - Real.cos (u * x)) / u ^ 2) := by
        refine le_trans (setLIntegral_mono' measurableSet_Ioo fun u hu => ENNReal.ofReal_le_ofReal ?_)
          (lintegral_mono_set fun u hu => ?_)
        · have b1 : 1 < u * |x| := by have := hu.1; rwa [div_lt_iff₀ hxp] at this
          have b2 : u * |x| < 2 := by have := hu.2; rwa [lt_div_iff₀ hxp] at this
          have hu0 : 0 < u := lt_trans (by positivity) hu.1
          have b3 : Real.cos (u * x) = Real.cos (u * |x|) := by
            rw [← Real.cos_abs (u * x), abs_mul, abs_of_pos hu0]
          have b4 : Real.cos (u * |x|) ≤ Real.cos 1 :=
            Real.cos_le_cos_of_nonneg_of_le_pi zero_le_one (by linarith [Real.pi_gt_three]) b1.le
          rw [b3, le_div_iff₀ (by positivity)]
          have b5 : (u * |x|) ^ 2 ≤ 4 := by nlinarith
          have b6 : c * (u * |x|) ^ 2 ≤ c * 4 := mul_le_mul_of_nonneg_left b5 hc0.le
          have b7 : c * 4 = 1 - Real.cos 1 := by rw [hc]; ring
          nlinarith
        · have : 1 < 1 / |x| := by rw [lt_div_iff₀ hxp]; linarith
          exact lt_trans this hu.1
      refine le_trans (le_of_eq ?_) h3
      rw [setLIntegral_const, Real.volume_Ioo, ← ENNReal.ofReal_mul hc0.le, ← ENNReal.ofReal_mul (by positivity)]
      congr 1; field_simp; ring
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hJ,
      ENNReal.mul_top (by rw [Ne, ENNReal.ofReal_eq_zero, not_le]; exact hc0)] at h2
    exact top_le_iff.1 h2

lemma partA {nu : Measure ℝ} [SigmaFinite nu] (h : IsLevyMeasure nu) (g s : ℝ) (hs : 0 ≤ s) (hv : InfiniteVariation s nu)
    (hb : ∃ C U : ℝ, ∀ u, U ≤ u → ‖psi g s nu u‖ ≤ C * u) (r : ℝ) : s1 (psi g s nu) r = ⊤ := by
  obtain ⟨C, U, hU⟩ := hb
  obtain ⟨K, hK0, hK⟩ := psi_growth h g s hs
  set B := 1 + |r| + (|C| + K * (1 + U ^ 2)) with hB
  have hB0 : 0 < B := by positivity
  have hp0 : ∀ u, (psi g s nu u).re ≤ 0 := fun u =>
    (psi_re_le h g s u).trans (by have := mul_nonneg hs (sq_nonneg u); linarith)
  have hpsi : ∀ u, 1 < u → ‖psi g s nu u‖ ≤ (|C| + K * (1 + U ^ 2)) * u := by
    intro u hu
    have n1 : 0 ≤ K * (1 + U ^ 2) := by positivity
    by_cases hc : U ≤ u
    · have := hU u hc
      nlinarith [le_abs_self C, mul_nonneg n1 (by linarith : (0:ℝ) ≤ u), mul_le_mul_of_nonneg_right (le_abs_self C) (by linarith : (0:ℝ) ≤ u)]
    · push Not at hc
      have h1 := hK u
      have h2 : K * (1 + u ^ 2) ≤ K * (1 + U ^ 2) := mul_le_mul_of_nonneg_left (by nlinarith) hK0
      nlinarith [mul_nonneg (abs_nonneg C) (by linarith : (0:ℝ) ≤ u)]
  have h1 : ENNReal.ofReal (1 / B ^ 2) * ∫⁻ u in Set.Ioi (1:ℝ), ENNReal.ofReal (-(psi g s nu u).re / u ^ 2) ≤
      ∫⁻ u : ℝ, ENNReal.ofReal (1 / (1 + Complex.I * (u * r : ℝ) - psi g s nu u)).re := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine le_trans (setLIntegral_mono' measurableSet_Ioi fun u hu => ?_) (setLIntegral_le_lintegral _ _)
    have hu1 : 1 < u := hu
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [g_eq]
    have a1 : ‖z (psi g s nu) r u‖ ≤ B * u := by
      calc _ ≤ ‖(1:ℂ)‖ + ‖Complex.I * ((u * r : ℝ) : ℂ)‖ + ‖psi g s nu u‖ :=
            (norm_sub_le _ _).trans (by gcongr; exact norm_add_le _ _)
        _ ≤ 1 * u + |r| * u + (|C| + K * (1 + U ^ 2)) * u := by
            gcongr
            · rw [norm_one]; linarith
            · rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
                abs_of_pos (by linarith : 0 < u), mul_comm]
            · exact hpsi u hu1
        _ = _ := by rw [hB]; ring
    have a2 := z_norm (psi g s nu) r u
    have a3 := hp0 u
    have a4 : 0 < ‖z (psi g s nu) r u‖ := by linarith
    have a5 : ‖z (psi g s nu) r u‖ ^ 2 ≤ B ^ 2 * u ^ 2 := by rw [← mul_pow]; gcongr
    have hu0 : 0 < u := by linarith
    calc 1 / B ^ 2 * (-(psi g s nu u).re / u ^ 2) = (-(psi g s nu u).re) / (B ^ 2 * u ^ 2) := by field_simp
      _ ≤ (1 - (psi g s nu u).re) / (B ^ 2 * u ^ 2) := by gcongr; linarith
      _ ≤ _ := by gcongr; linarith
  rw [infvar h g s hs hv, ENNReal.mul_top (by rw [Ne, ENNReal.ofReal_eq_zero, not_le]; positivity), top_le_iff] at h1
  rw [s1, h1, ENNReal.mul_top (by rw [Ne, ENNReal.ofReal_eq_zero, not_le]; positivity)]

end LevyDich

theorem OMA.solution : type_of% @OMA.S_arxiv_2205_14416_c2.main := by
  intro g s nu _ hs h hv
  have hp := LevyDich.psi_re_le h g s
  refine ⟨fun hb r => LevyDich.partA h g s hs hv hb r, fun hb => LevyDich.partB _ (fun u => (hp u).trans ?_) hb,
    fun h0 => LevyDich.partC _ s (lt_of_le_of_ne hs (Ne.symm h0)) hp⟩
  have := mul_nonneg hs (sq_nonneg u); linarith
