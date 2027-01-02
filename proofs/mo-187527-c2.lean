import OMAStatements.S_mo_187527_c2
import Mathlib

namespace Pmo_187527_c2
open OMA.S_mo_187527_c2 MeasureTheory FourierTransform SchwartzMap
open scoped ENNReal

/-- The energy. -/
noncomputable def en (g : ℝ → ℂ) : ℝ≥0∞ := ∫⁻ x, ‖g x‖ₑ ^ 2

lemma en_eq (g : ℝ → ℂ) : eLpNorm g 2 volume ^ (2 : ℝ) = en g := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat, one_div]
  rw [← ENNReal.rpow_ofNat, ← ENNReal.rpow_mul]
  simp [en]

lemma eL_eq (g : ℝ → ℂ) : eLpNorm g 2 volume = en g ^ (1 / 2 : ℝ) := by
  rw [← en_eq, ← ENNReal.rpow_mul]; simp

lemma en_schwartz (g : 𝓢(ℝ, ℂ)) : en g = ENNReal.ofReal (∫ x, ‖g x‖ ^ 2) := by
  rw [ofReal_integral_eq_lintegral_ofReal]
  · refine lintegral_congr fun x => ?_
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  · exact (g.memLp 2 volume).integrable_norm_pow (by norm_num)
  · exact Filter.Eventually.of_forall fun x => by positivity

lemma planch (g : 𝓢(ℝ, ℂ)) : en (𝓕 (g : ℝ → ℂ)) = en g := by
  have h := integral_norm_sq_fourier g
  rw [en_schwartz g, ← h, ← en_schwartz]; rfl

lemma planch_inv (g : 𝓢(ℝ, ℂ)) : en (𝓕⁻ (g : ℝ → ℂ)) = en g := by
  have h := planch (𝓕⁻ g)
  rw [fourierInv_coe] at h
  rw [← h, ← fourierInv_coe, ← fourier_coe, FourierTransform.fourier_fourierInv_eq]

lemma exists_deriv (f : 𝓢(ℝ, ℂ)) (m : ℕ) : ∃ g : 𝓢(ℝ, ℂ), (g : ℝ → ℂ) = iteratedDeriv m f := by
  induction m with
  | zero => exact ⟨f, by simp⟩
  | succ m ih =>
    obtain ⟨g, hg⟩ := ih
    refine ⟨derivCLM ℂ ℂ g, ?_⟩
    rw [iteratedDeriv_succ, ← hg]; rfl

lemma four_deriv (f : 𝓢(ℝ, ℂ)) (m : ℕ) (x : ℝ) :
    ‖𝓕 (iteratedDeriv m f) x‖ₑ ^ 2 = ENNReal.ofReal ((2 * Real.pi) ^ (2 * m) * |x| ^ (2 * m)) *
      ‖𝓕 (f : ℝ → ℂ) x‖ₑ ^ 2 := by
  rw [Real.fourier_iteratedDeriv (N := ⊤) (f.smooth ⊤) (fun n _ => by
    obtain ⟨g, hg⟩ := exists_deriv f n
    rw [← hg]; exact g.integrable) le_top]
  change ‖(2 * Real.pi * Complex.I * x : ℂ) ^ m • 𝓕 (f : ℝ → ℂ) x‖ₑ ^ 2 = _
  rw [smul_eq_mul, enorm_mul, mul_pow (‖_‖ₑ)]
  congr 1
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  congr 1
  simp only [norm_pow, norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_I, mul_one,
    Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  ring

/-- The phase. -/
noncomputable def ph (t : ℝ) : ℝ := ‖(Real.fourierChar t : ℂ) - 1‖ ^ 2

lemma ph_cont : Continuous ph := by
  unfold ph
  have : Continuous fun t : ℝ => (Real.fourierChar t : ℂ) :=
    continuous_subtype_val.comp Real.continuous_fourierChar
  fun_prop

lemma diff_en (g : 𝓢(ℝ, ℂ)) (h : ℝ) : en (fun x => g (x + h) - g x) =
    ∫⁻ x, ENNReal.ofReal (ph (h * x)) * ‖𝓕 (g : ℝ → ℂ) x‖ₑ ^ 2 := by
  let T : 𝓢(ℝ, ℂ) := compSubConstCLM ℂ (-h) g
  have hT : ∀ x, T x = g (x + h) := fun x => by simp [T]
  have e : (fun x => g (x + h) - g x) = ((T - g : 𝓢(ℝ, ℂ)) : ℝ → ℂ) := by
    funext x; rw [sub_apply, hT]
  rw [e, ← planch]
  refine lintegral_congr fun x => ?_
  have e2 : 𝓕 ((T - g : 𝓢(ℝ, ℂ)) : ℝ → ℂ) x =
      ((Real.fourierChar (h * x) : ℂ) - 1) * 𝓕 (g : ℝ → ℂ) x := by
    have h1 : 𝓕 (T : ℝ → ℂ) x = (Real.fourierChar (h * x) : ℂ) * 𝓕 (g : ℝ → ℂ) x := by
      have := congrFun (Fourier.fourierIntegral_comp_add_right Real.fourierChar volume (g : ℝ → ℂ) h) x
      have e3 : (T : ℝ → ℂ) = (g : ℝ → ℂ) ∘ fun v => v + h := funext hT
      rw [e3]
      rw [Real.fourier_real_eq, Real.fourier_real_eq]
      exact this
    have h2 : 𝓕 ((T - g : 𝓢(ℝ, ℂ)) : ℝ → ℂ) x = 𝓕 (T : ℝ → ℂ) x - 𝓕 (g : ℝ → ℂ) x := by
      rw [← fourier_coe, ← fourier_coe, ← fourier_coe, sub_eq_add_neg, FourierTransform.fourier_add, FourierTransform.fourier_neg, sub_eq_add_neg]; rfl
    rw [h2, h1]; ring
  rw [e2, enorm_mul, mul_pow]
  congr 1
  rw [ph, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- The constant. -/
noncomputable def K (a : ℝ) : ℝ≥0∞ := ∫⁻ t : ℝ, ENNReal.ofReal (ph t / |t| ^ (2 * a + 1))

lemma ph_le (t : ℝ) : ph t ≤ (2 * Real.pi * t) ^ 2 := by
  have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2 * Real.pi * t)
  have e : (Real.fourierChar t : ℂ) = Complex.exp (Complex.I * (2 * Real.pi * t : ℝ)) := by
    rw [Real.fourierChar_apply]; congr 1; push_cast; ring
  rw [ph, e, ← sq_abs (2 * Real.pi * t)]
  exact pow_le_pow_left₀ (norm_nonneg _) (by simpa using h) 2

lemma ph_le' (t : ℝ) : ph t ≤ 4 := by
  have h : ‖(Real.fourierChar t : ℂ) - 1‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [Circle.norm_coe, norm_one]; norm_num
  have := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [ph]; linarith

lemma K_fin {a : ℝ} (h0 : 0 < a) (h1 : a < 1) : K a ≠ ⊤ := by
  let F : ℝ → ℝ := fun t => ph t / |t| ^ (2 * a + 1)
  have hm : Measurable F := by
    have := ph_cont.measurable
    fun_prop
  have hF0 : ∀ t, 0 ≤ F t := fun t => div_nonneg (by unfold ph; positivity) (by positivity)
  have hneg : ∀ t, ph (-t) = ph t := by
    intro t
    have : (Real.fourierChar (-t) : ℂ) - 1 = (starRingEnd ℂ) ((Real.fourierChar t : ℂ) - 1) := by
      rw [map_sub, map_one, AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]
    rw [ph, this, RCLike.norm_conj, ph]
  have i1 : IntegrableOn F (Set.Ioc 0 1) := by
    have : IntegrableOn (fun t : ℝ => (2 * Real.pi) ^ 2 * t ^ (1 - 2 * a)) (Set.Ioc 0 1) := by
      refine Integrable.const_mul ?_ _
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
        (intervalIntegral.intervalIntegrable_rpow' (by linarith))
    refine this.mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (hF0 t)]
    change ph t / |t| ^ (2 * a + 1) ≤ _
    rw [abs_of_pos ht.1, div_le_iff₀ (Real.rpow_pos_of_pos ht.1 _), mul_assoc, ← Real.rpow_add ht.1]
    have : 1 - 2 * a + (2 * a + 1) = (2 : ℕ) := by push_cast; ring
    rw [this, Real.rpow_natCast]
    exact (ph_le t).trans (by rw [mul_pow])
  have i2 : IntegrableOn F (Set.Ioi 1) := by
    have : IntegrableOn (fun t : ℝ => 4 * t ^ (-(2 * a + 1))) (Set.Ioi 1) :=
      Integrable.const_mul (integrableOn_Ioi_rpow_of_lt (by linarith) one_pos) _
    refine this.mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : (0 : ℝ) < t := lt_trans one_pos ht
    rw [Real.norm_eq_abs, abs_of_nonneg (hF0 t)]
    change ph t / |t| ^ (2 * a + 1) ≤ _
    rw [abs_of_pos ht0, Real.rpow_neg ht0.le, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (ph_le' t) (Real.rpow_nonneg ht0.le _)
  have i3 : IntegrableOn F (Set.Ioi 0) := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]; exact i1.union i2
  have i4 : IntegrableOn F (Set.Iic 0) := by
    have h2 := (integrableOn_Ici_iff_integrableOn_Ioi (by simp)).2 i3
    have h3 := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding (f := F) (s := Set.Ici 0)
    have h4 := h3.2 h2
    have h5 : F ∘ Neg.neg = F := by funext t; simp [F, hneg]
    rw [h5] at h4
    simpa using h4
  have i5 : Integrable F := by
    rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]; exact i4.union i3
  have := i5.lintegral_lt_top
  exact this.ne

lemma K_pos (a : ℝ) : K a ≠ 0 := by
  intro h
  have hm : Measurable fun t : ℝ => ENNReal.ofReal (ph t / |t| ^ (2 * a + 1)) := by
    have := ph_cont.measurable
    fun_prop
  have h1 := (lintegral_eq_zero_iff hm).1 h
  have h2 : volume {t : ℝ | ¬ (ENNReal.ofReal (ph t / |t| ^ (2 * a + 1)) = 0)} = 0 := h1
  have h3 : Set.Ioo (0 : ℝ) 1 ⊆ {t : ℝ | ¬ (ENNReal.ofReal (ph t / |t| ^ (2 * a + 1)) = 0)} := by
    intro t ht
    simp only [Set.mem_ofPred_eq, ENNReal.ofReal_eq_zero, not_le]
    refine div_pos ?_ (Real.rpow_pos_of_pos (abs_pos.2 ht.1.ne') _)
    have : (Real.fourierChar t : ℂ) ≠ 1 := by
      rw [Real.fourierChar_apply]
      intro h
      obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h
      have h4 : (t : ℂ) = n := by
        have : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
        apply mul_left_cancel₀ this
        rw [mul_comm _ (n : ℂ), ← hn]; push_cast; ring
      have h5 : t = n := by exact_mod_cast h4
      have h6 := ht.1; have h7 := ht.2
      rw [h5] at h6 h7
      have h8 : (0 : ℤ) < n := by exact_mod_cast h6
      have h9 : n < (1 : ℤ) := by exact_mod_cast h7
      omega
    unfold ph
    have := norm_pos_iff.2 (sub_ne_zero.2 this)
    positivity
  have := measure_mono_null h3 h2
  simp at this

lemma K_scale {a : ℝ} (h0 : 0 < a) (x : ℝ) :
    ∫⁻ h : ℝ, ENNReal.ofReal (ph (h * x) / |h| ^ (2 * a + 1)) =
      ENNReal.ofReal (|x| ^ (2 * a)) * K a := by
  rcases eq_or_ne x 0 with rfl | hx
  · have : ph 0 = 0 := by simp [ph]
    simp [this, Real.zero_rpow (show 2 * a ≠ 0 by positivity)]
  have hx' : 0 < |x| := abs_pos.2 hx
  have hm : Measurable fun t : ℝ => ENNReal.ofReal (ph t / |t| ^ (2 * a + 1)) := by
    have := ph_cont.measurable
    fun_prop
  have e : K a = ENNReal.ofReal |x| * ∫⁻ h : ℝ, ENNReal.ofReal (ph (x * h) / |x * h| ^ (2 * a + 1)) := by
    unfold K
    conv_lhs => rw [← Real.smul_map_volume_mul_left hx]
    rw [lintegral_smul_measure, lintegral_map hm (measurable_const_mul x), smul_eq_mul]
  rw [e, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun h => ?_
  rw [← ENNReal.ofReal_mul (abs_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _), mul_comm x h, Real.rpow_add hx' (2 * a) 1,
    Real.rpow_one]
  have h1 : |x| ^ (2 * a) ≠ 0 := (Real.rpow_pos_of_pos hx' _).ne'
  have h2 := hx'.ne'
  by_cases h3 : |h| ^ (2 * a + 1) = 0
  · simp [h3]
  · field_simp

/-- The weighted energy. -/
noncomputable def Y (s : ℝ) (f : ℝ → ℂ) : ℝ≥0∞ := ∫⁻ x, ENNReal.ofReal (|x| ^ (2 * s)) * ‖𝓕 f x‖ₑ ^ 2

lemma meas_four (f : 𝓢(ℝ, ℂ)) : Measurable fun x => ‖𝓕 (f : ℝ → ℂ) x‖ₑ ^ 2 := by
  have : Continuous (𝓕 (f : ℝ → ℂ)) := (𝓕 f).continuous
  exact (this.measurable.enorm).pow_const 2

lemma diff_int (f : 𝓢(ℝ, ℂ)) (m : ℕ) {s : ℝ} (h0 : (m : ℝ) < s)
    (h1 : s < m + 1) :
    ∫⁻ h : ℝ, (eLpNorm (fun x => iteratedDeriv m f (x + h) - iteratedDeriv m f x) 2 volume /
      ENNReal.ofReal (|h| ^ (s - m))) ^ (2 : ℝ) / ENNReal.ofReal |h| =
    ENNReal.ofReal ((2 * Real.pi) ^ (2 * m)) * K (s - m) * Y s f := by
  obtain ⟨g, hg⟩ := exists_deriv f m
  have hpm := ph_cont.measurable
  have step : ∀ᵐ h : ℝ, (eLpNorm (fun x => iteratedDeriv m f (x + h) - iteratedDeriv m f x) 2 volume /
      ENNReal.ofReal (|h| ^ (s - m))) ^ (2 : ℝ) / ENNReal.ofReal |h| =
      ∫⁻ x, ENNReal.ofReal (ph (h * x) / |h| ^ (2 * (s - m) + 1)) * ‖𝓕 (g : ℝ → ℂ) x‖ₑ ^ 2 := by
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with h hh
    have hh' : 0 < |h| := abs_pos.2 hh
    have hp := Real.rpow_pos_of_pos hh' (s - m)
    have hp2 := Real.rpow_pos_of_pos hh' (2 * (s - m) + 1)
    rw [ENNReal.div_rpow_of_nonneg _ _ (by norm_num), en_eq, ← hg, diff_en,
      ENNReal.ofReal_rpow_of_pos hp, ← Real.rpow_mul hh'.le, div_eq_mul_inv, div_eq_mul_inv, mul_assoc,
      ← ENNReal.mul_inv (Or.inr ENNReal.ofReal_ne_top) (Or.inl ENNReal.ofReal_ne_top),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hh'.le _), ← Real.rpow_add_one hh'.ne',
      mul_comm (s - m) 2, ← ENNReal.ofReal_inv_of_pos hp2, mul_comm,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun x => ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 hp2.le), div_eq_inv_mul]
  rw [lintegral_congr_ae step, lintegral_lintegral_swap]
  · rw [Y, ← lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_)]
    · refine lintegral_congr fun x => ?_
      rw [lintegral_mul_const' _ _ (by simp), K_scale (by linarith), hg, four_deriv,
        ENNReal.ofReal_mul (by positivity)]
      have : ENNReal.ofReal (|x| ^ (2 * s)) =
          ENNReal.ofReal (|x| ^ (2 * (s - m))) * ENNReal.ofReal (|x| ^ (2 * m)) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [← Real.rpow_natCast, ← Real.rpow_add_of_nonneg (abs_nonneg _) (by linarith) (by positivity)]
        congr 1; push_cast; ring
      rw [this]; ring
    · exact K_fin (by linarith) (by linarith)
  · refine Measurable.aemeasurable ?_
    refine Measurable.mul (f := fun z : ℝ × ℝ => ENNReal.ofReal (ph (z.1 * z.2) / |z.1| ^ (2 * (s - m) + 1)))
      (g := fun z : ℝ × ℝ => ‖𝓕 (g : ℝ → ℂ) z.2‖ₑ ^ 2) ?_ ((meas_four g).comp measurable_snd)
    fun_prop

lemma p_zero {phi : ℝ → ℝ} (h1 : ∀ x, |x| ≤ 1 → phi x = 1) (k : ℕ) (x : ℝ) (hx : |x| ≤ 2 ^ k) :
    piece phi (k + 1) x = 0 := by
  have a1 : ∀ j, k ≤ j → phi (x / 2 ^ j) = 1 := by
    intro j hj
    apply h1
    rw [abs_div, abs_of_pos (show (0 : ℝ) < 2 ^ j by positivity), div_le_one (by positivity)]
    exact hx.trans (pow_le_pow_right₀ one_le_two hj)
  change phi (x / 2 ^ (k + 1)) - phi (x / 2 ^ k) = 0
  rw [a1 _ (by omega), a1 _ le_rfl, sub_self]

lemma p_zero' {phi : ℝ → ℝ} (h2 : ∀ x, 2 ≤ |x| → phi x = 0) (k : ℕ) (x : ℝ)
    (hx : 2 ^ (k + 1) ≤ |x|) : piece phi k x = 0 := by
  have a1 : ∀ j, j ≤ k → phi (x / 2 ^ j) = 0 := by
    intro j hj
    apply h2
    rw [abs_div, abs_of_pos (show (0 : ℝ) < 2 ^ j by positivity), le_div_iff₀ (by positivity),
      ← pow_succ']
    exact (pow_le_pow_right₀ one_le_two (by omega)).trans hx
  cases k with
  | zero => simpa [piece] using a1 0 le_rfl
  | succ k =>
    change phi (x / 2 ^ (k + 1)) - phi (x / 2 ^ k) = 0
    rw [a1 _ le_rfl, a1 _ (by omega), sub_self]

lemma p_sum (phi : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    ∑ k ∈ Finset.range (n + 1), piece phi k x = phi (x / 2 ^ n) := by
  induction n with
  | zero => simp [piece]
  | succ n ih => rw [Finset.sum_range_succ, ih, piece]; ring

lemma weight {phi : ℝ → ℝ} (hc : Continuous phi) (h1 : ∀ x, |x| ≤ 1 → phi x = 1)
    (h2 : ∀ x, 2 ≤ |x| → phi x = 0) {s : ℝ} (hs : 0 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ,
      ∑' k : ℕ, ENNReal.ofReal (((2 : ℝ) ^ ((k : ℝ) * s)) ^ 2 * piece phi k x ^ 2) ≤
        ENNReal.ofReal (C * (1 + |x| ^ (2 * s))) ∧
      ENNReal.ofReal (1 + |x| ^ (2 * s)) ≤ ENNReal.ofReal C *
        ∑' k : ℕ, ENNReal.ofReal (((2 : ℝ) ^ ((k : ℝ) * s)) ^ 2 * piece phi k x ^ 2) := by
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ x, |phi x| ≤ M := by
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := (-2 : ℝ)) (b := 2)).exists_bound_of_continuousOn
      hc.continuousOn
    refine ⟨max M 0, fun x => ?_⟩
    by_cases hx : |x| ≤ 2
    · exact (hM x (abs_le.1 hx)).trans (le_max_left _ _)
    · rw [h2 x (by linarith), abs_zero]; exact le_max_right _ _
  have hpM : ∀ k x, piece phi k x ^ 2 ≤ 4 * M ^ 2 := by
    intro k x
    have h0 := (abs_nonneg _).trans (hM 0)
    have : |piece phi k x| ≤ 2 * M := by
      cases k with
      | zero => exact (hM x).trans (by linarith)
      | succ k =>
        refine (abs_sub _ _).trans ?_
        linarith [hM (x / 2 ^ (k + 1)), hM (x / 2 ^ k)]
    have := pow_le_pow_left₀ (abs_nonneg _) this 2
    rw [sq_abs] at this; linarith
  let B : ℝ := ((2 : ℝ) ^ s) ^ 2
  have hB : 1 ≤ B := one_le_pow₀ (Real.one_le_rpow one_le_two hs.le)
  refine ⟨4 * B + 4 * M ^ 2 * (1 + B), by positivity, fun x => ?_⟩
  have hM2 : 0 ≤ 4 * M ^ 2 * (1 + B) := by positivity
  rcases lt_or_ge |x| 1 with hx | hx
  · have e : ∑' k : ℕ, ENNReal.ofReal (((2 : ℝ) ^ ((k : ℝ) * s)) ^ 2 * piece phi k x ^ 2) = 1 := by
      rw [tsum_eq_single 0]
      · simp [piece, h1 x hx.le]
      · intro k hk
        obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
        rw [Nat.succ_eq_add_one, p_zero h1 j x (hx.le.trans (one_le_pow₀ one_le_two))]; simp
    have h3 : |x| ^ (2 * s) ≤ 1 := Real.rpow_le_one (abs_nonneg _) hx.le (by linarith)
    have h4 : 0 ≤ |x| ^ (2 * s) := by positivity
    rw [e, mul_one]
    constructor
    · rw [← ENNReal.ofReal_one]; apply ENNReal.ofReal_le_ofReal; nlinarith
    · apply ENNReal.ofReal_le_ofReal; linarith
  · obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near hx one_lt_two
    have hz : ∀ k, k ∉ ({n, n + 1} : Finset ℕ) → piece phi k x = 0 := by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      rcases lt_or_ge k n with h | h
      · exact p_zero' h2 k x ((pow_le_pow_right₀ one_le_two (by omega)).trans hn1)
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
        exact p_zero h1 j x (hn2.le.trans (pow_le_pow_right₀ one_le_two (by omega)))
    have hsum : piece phi n x + piece phi (n + 1) x = 1 := by
      have h3 := p_sum phi (n + 1) x
      rw [h1] at h3
      · rw [← h3, ← Finset.sum_pair (f := fun k => piece phi k x) (show n ≠ n + 1 by omega)]
        refine Finset.sum_subset (fun k hk => ?_) (fun k _ hk => hz k hk)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        exact Finset.mem_range.2 (by omega)
      · rw [abs_div, abs_of_pos (show (0 : ℝ) < 2 ^ (n + 1) by positivity), div_le_one (by positivity)]
        exact hn2.le
    let A : ℝ := ((2 : ℝ) ^ ((n : ℝ) * s)) ^ 2
    have hA : 0 < A := by positivity
    have hA1 : ((2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) * s)) ^ 2 = A * B := by
      rw [← mul_pow, ← Real.rpow_add two_pos]; congr 2; push_cast; ring
    have conv : ∀ j : ℕ, ((2 : ℝ) ^ j) ^ (2 * s) = ((2 : ℝ) ^ ((j : ℝ) * s)) ^ 2 := by
      intro j
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le,
        ← Real.rpow_mul two_pos.le]
      congr 1; push_cast; ring
    have hX1 : A ≤ |x| ^ (2 * s) := by
      have := Real.rpow_le_rpow (by positivity) hn1 (show 0 ≤ 2 * s by linarith)
      rwa [conv] at this
    have hX2 : |x| ^ (2 * s) ≤ A * B := by
      have := Real.rpow_le_rpow (by positivity) hn2.le (show 0 ≤ 2 * s by linarith)
      rwa [conv, hA1] at this
    have hX3 : 1 ≤ |x| ^ (2 * s) := Real.one_le_rpow hx (by linarith)
    have e : ∑' k : ℕ, ENNReal.ofReal (((2 : ℝ) ^ ((k : ℝ) * s)) ^ 2 * piece phi k x ^ 2) =
        ENNReal.ofReal (A * piece phi n x ^ 2 + A * B * piece phi (n + 1) x ^ 2) := by
      rw [tsum_eq_sum (s := {n, n + 1}) (fun k hk => by rw [hz k hk]; simp),
        Finset.sum_pair (show n ≠ n + 1 by omega), hA1,
        ENNReal.ofReal_add (by positivity) (by positivity)]
    rw [e, ← ENNReal.ofReal_mul (by positivity)]
    have b1 := hpM n x
    have b2 := hpM (n + 1) x
    have b3 : 1 ≤ 2 * (piece phi n x ^ 2 + piece phi (n + 1) x ^ 2) := by
      nlinarith [sq_nonneg (piece phi n x - piece phi (n + 1) x)]
    set u := piece phi n x ^ 2
    set v := piece phi (n + 1) x ^ 2
    have hu : 0 ≤ u := sq_nonneg _
    have hv : 0 ≤ v := sq_nonneg _
    constructor <;> apply ENNReal.ofReal_le_ofReal
    · have h3 : A * u + A * B * v ≤ A * (4 * M ^ 2 * (1 + B)) := by
        have : u + B * v ≤ 4 * M ^ 2 * (1 + B) := by nlinarith
        nlinarith
      have h4 : A * (4 * M ^ 2 * (1 + B)) ≤ |x| ^ (2 * s) * (4 * M ^ 2 * (1 + B)) :=
        mul_le_mul_of_nonneg_right hX1 hM2
      have h5 : 0 ≤ 4 * B * (1 + |x| ^ (2 * s)) := by positivity
      nlinarith
    · have h3 : A ≤ 2 * (A * u + A * B * v) := by
        have : u + v ≤ u + B * v := by nlinarith
        have : 1 ≤ 2 * (u + B * v) := by linarith
        nlinarith
      have h4 : 0 ≤ A * u + A * B * v := by positivity
      have h5 : 1 + |x| ^ (2 * s) ≤ 2 * (A * B) := by linarith
      have h6 : A * B ≤ 2 * B * (A * u + A * B * v) := by nlinarith
      have h7 : 0 ≤ 4 * M ^ 2 * (1 + B) * (A * u + A * B * v) := mul_nonneg hM2 h4
      nlinarith

lemma piece_smooth {phi : ℝ → ℝ} (hc : ContDiff ℝ (⊤ : ℕ∞) phi) (k : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (piece phi k) := by
  cases k with
  | zero => exact hc
  | succ k =>
    exact (hc.comp (contDiff_id.div_const _)).sub (hc.comp (contDiff_id.div_const _))

lemma piece_energy {phi : ℝ → ℝ} (hc : ContDiff ℝ (⊤ : ℕ∞) phi) (h2 : ∀ x, 2 ≤ |x| → phi x = 0) (k : ℕ)
    (f : 𝓢(ℝ, ℂ)) : en (𝓕⁻ fun x : ℝ => (piece phi k x : ℂ) * 𝓕 (f : ℝ → ℂ) x) =
      ∫⁻ x, ENNReal.ofReal (piece phi k x ^ 2) * ‖𝓕 (f : ℝ → ℂ) x‖ₑ ^ 2 := by
  have sm : ContDiff ℝ (⊤ : ℕ∞) fun x : ℝ => (piece phi k x : ℂ) * 𝓕 (f : ℝ → ℂ) x :=
    (Complex.ofRealCLM.contDiff.comp (piece_smooth hc k)).mul ((𝓕 f).smooth ⊤)
  have cs : HasCompactSupport fun x : ℝ => (piece phi k x : ℂ) * 𝓕 (f : ℝ → ℂ) x := by
    refine HasCompactSupport.intro (isCompact_Icc (a := -(2 : ℝ) ^ (k + 1)) (b := 2 ^ (k + 1)))
      fun x hx => ?_
    rw [p_zero' h2 k x (by
      by_contra h
      exact hx (abs_le.1 (not_le.1 h).le))]
    simp
  have := planch_inv (cs.toSchwartzMap sm)
  have e : ((cs.toSchwartzMap sm : 𝓢(ℝ, ℂ)) : ℝ → ℂ) =
    fun x : ℝ => (piece phi k x : ℂ) * 𝓕 (f : ℝ → ℂ) x := rfl
  rw [e] at this
  rw [this]
  refine lintegral_congr fun x => ?_
  rw [enorm_mul, mul_pow]
  congr 1
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Complex.norm_real, Real.norm_eq_abs, sq_abs]

lemma besov_eq {phi : ℝ → ℝ} (hc : ContDiff ℝ (⊤ : ℕ∞) phi) (h2 : ∀ x, 2 ≤ |x| → phi x = 0) (s : ℝ)
    (f : 𝓢(ℝ, ℂ)) : besovNorm phi s 2 2 f = (∫⁻ x,
      (∑' k : ℕ, ENNReal.ofReal (((2 : ℝ) ^ ((k : ℝ) * s)) ^ 2 * piece phi k x ^ 2)) *
        ‖𝓕 (f : ℝ → ℂ) x‖ₑ ^ 2) ^ (1 / 2 : ℝ) := by
  unfold besovNorm
  congr 1
  simp_rw [← ENNReal.tsum_mul_right]
  rw [lintegral_tsum]
  · refine tsum_congr fun k => ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), en_eq, piece_energy hc h2,
      ENNReal.rpow_ofNat, ← ENNReal.ofReal_pow (by positivity),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun x => ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  · intro k
    have := (piece_smooth hc k).continuous.measurable
    exact (Measurable.mul (by fun_prop) (meas_four f)).aemeasurable

lemma NY (s : ℝ) (f : 𝓢(ℝ, ℂ)) : en f + Y s f =
    ∫⁻ x, ENNReal.ofReal (1 + |x| ^ (2 * s)) * ‖𝓕 (f : ℝ → ℂ) x‖ₑ ^ 2 := by
  rw [← planch, en, Y, ← lintegral_add_left (meas_four f)]
  refine lintegral_congr fun x => ?_
  rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one, add_mul, one_mul]

lemma en_fin (f : 𝓢(ℝ, ℂ)) : en f ≠ ⊤ := by rw [en_schwartz]; exact ENNReal.ofReal_ne_top

lemma Y_fin (f : 𝓢(ℝ, ℂ)) (m : ℕ) {s : ℝ} (h0 : 0 < s) (h1 : s < m + 1) : Y s f ≠ ⊤ := by
  obtain ⟨g, hg⟩ := exists_deriv f (m + 1)
  have : Y s f ≤ en f + en g := by
    rw [← planch f, ← planch g, en, en, ← lintegral_add_left (meas_four f), Y]
    refine lintegral_mono fun x => ?_
    rw [hg, four_deriv, ← one_add_mul]
    refine mul_le_mul_left ?_ _
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have a1 : 1 ≤ (2 * Real.pi) ^ (2 * (m + 1)) := one_le_pow₀ (by linarith [Real.pi_gt_three])
    have a2 : 0 ≤ |x| ^ (2 * (m + 1)) := by positivity
    have a3 : |x| ^ (2 * s) ≤ 1 + |x| ^ (2 * (m + 1)) := by
      rcases le_total |x| 1 with h | h
      · linarith [Real.rpow_le_one (abs_nonneg x) h (show 0 ≤ 2 * s by linarith)]
      · have := Real.rpow_le_rpow_of_exponent_le h (show 2 * s ≤ ((2 * (m + 1) : ℕ) : ℝ) by
          push_cast; linarith)
        rw [Real.rpow_natCast] at this
        linarith
    nlinarith
  exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨en_fin f, en_fin g⟩) this

lemma alg {k c : ℝ≥0∞} (hk0 : k ≠ 0) (hk : k ≠ ⊤) (hc : c ≠ ⊤) :
    ∃ C : ℝ, 0 < C ∧ ∀ n y b : ℝ≥0∞, b ≤ c * (n + y) → n + y ≤ c * b →
      n ^ (1 / 2 : ℝ) + (k * y) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal C * b ^ (1 / 2 : ℝ) ∧
      b ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal C * (n ^ (1 / 2 : ℝ) + (k * y) ^ (1 / 2 : ℝ)) := by
  have hh : (0 : ℝ) ≤ 1 / 2 := by norm_num
  set l := k ^ (1 / 2 : ℝ) with hl
  set d := c ^ (1 / 2 : ℝ) with hd
  have hl1 : l ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hh hk
  have hl0 : l ≠ 0 := by
    rw [hl, Ne, ENNReal.rpow_eq_zero_iff]; simp [hk0, hk]
  have hd1 : d ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hh hc
  let Z := (1 + l) * d + d * (1 + l⁻¹)
  have hZ : Z ≠ ⊤ := by
    simp only [Z]
    refine ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ?_ hd1, ENNReal.mul_ne_top hd1 ?_⟩
    · exact ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, hl1⟩
    · exact ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ENNReal.inv_ne_top.2 hl0⟩
  have hZ' : Z ≤ ENNReal.ofReal (Z.toReal + 1) := by
    conv_lhs => rw [← ENNReal.ofReal_toReal hZ]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  refine ⟨Z.toReal + 1, by positivity, fun n y b h1 h2 => ?_⟩
  have g1 := ENNReal.rpow_le_rpow h1 hh
  have g2 := ENNReal.rpow_le_rpow h2 hh
  rw [ENNReal.mul_rpow_of_nonneg _ _ hh, ← hd] at g1 g2
  rw [ENNReal.mul_rpow_of_nonneg _ _ hh, ← hl]
  constructor
  · calc n ^ (1 / 2 : ℝ) + l * y ^ (1 / 2 : ℝ)
        ≤ (n + y) ^ (1 / 2 : ℝ) + l * (n + y) ^ (1 / 2 : ℝ) := by
          gcongr
          · exact le_self_add
          · exact le_add_self
      _ = (1 + l) * (n + y) ^ (1 / 2 : ℝ) := by ring
      _ ≤ (1 + l) * (d * b ^ (1 / 2 : ℝ)) := by gcongr
      _ = ((1 + l) * d) * b ^ (1 / 2 : ℝ) := by ring
      _ ≤ _ := by gcongr; exact le_self_add.trans hZ'
  · have e : y ^ (1 / 2 : ℝ) = l⁻¹ * (l * y ^ (1 / 2 : ℝ)) := by
      rw [← mul_assoc, ENNReal.inv_mul_cancel hl0 hl1, one_mul]
    calc b ^ (1 / 2 : ℝ) ≤ d * (n + y) ^ (1 / 2 : ℝ) := g1
      _ ≤ d * (n ^ (1 / 2 : ℝ) + y ^ (1 / 2 : ℝ)) := by
          gcongr; exact ENNReal.rpow_add_le_add_rpow _ _ hh (by norm_num)
      _ = d * (n ^ (1 / 2 : ℝ) + l⁻¹ * (l * y ^ (1 / 2 : ℝ))) := by rw [← e]
      _ ≤ d * ((1 + l⁻¹) * (n ^ (1 / 2 : ℝ) + l * y ^ (1 / 2 : ℝ))) := by
          gcongr
          rw [add_mul, one_mul, mul_add]
          gcongr
          · exact le_self_add
          · exact le_add_self
      _ = (d * (1 + l⁻¹)) * (n ^ (1 / 2 : ℝ) + l * y ^ (1 / 2 : ℝ)) := by ring
      _ ≤ _ := by gcongr; exact le_add_self.trans hZ'

theorem sol : ∀ (phi : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) phi → (∀ x, |x| ≤ 1 → phi x = 1) →
    (∀ x, 2 ≤ |x| → phi x = 0) → ∀ (m : ℕ) (s : ℝ), (m : ℝ) < s → s < m + 1 →
    ∃ C : ℝ, 0 < C ∧ ∀ f : 𝓢(ℝ, ℂ),
      besovNorm phi s 2 2 f < ⊤ ∧
      diffNorm m s 2 2 f ≤ ENNReal.ofReal C * besovNorm phi s 2 2 f ∧
      besovNorm phi s 2 2 f ≤ ENNReal.ofReal C * diffNorm m s 2 2 f := by
  intro phi hc h1 h2 m s hm hm1
  have hs : 0 < s := lt_of_le_of_lt (Nat.cast_nonneg m) hm
  obtain ⟨C0, hC0, hW⟩ := weight hc.continuous h1 h2 hs
  obtain ⟨C, hC, hA⟩ := alg (k := ENNReal.ofReal ((2 * Real.pi) ^ (2 * m)) * K (s - m))
    (c := ENNReal.ofReal C0) (mul_ne_zero (by
      rw [Ne, ENNReal.ofReal_eq_zero, not_le]; have := Real.pi_pos; positivity) (K_pos _))
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (K_fin (by linarith) (by linarith)))
    ENNReal.ofReal_ne_top
  refine ⟨C, hC, fun f => ?_⟩
  have hd : diffNorm m s 2 2 f = en f ^ (1 / 2 : ℝ) +
      (ENNReal.ofReal ((2 * Real.pi) ^ (2 * m)) * K (s - m) * Y s f) ^ (1 / 2 : ℝ) := by
    rw [diffNorm, diff_int f m hm hm1, eL_eq]
  rw [hd, besov_eq hc h2]
  set b := ∫⁻ x, (∑' k : ℕ, ENNReal.ofReal (((2 : ℝ) ^ ((k : ℝ) * s)) ^ 2 * piece phi k x ^ 2)) *
        ‖𝓕 (f : ℝ → ℂ) x‖ₑ ^ 2 with hb
  have b1 : b ≤ ENNReal.ofReal C0 * (en f + Y s f) := by
    rw [NY, hb, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun x => ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul hC0.le]
    exact mul_le_mul_left (hW x).1 _
  have b2 : en f + Y s f ≤ ENNReal.ofReal C0 * b := by
    rw [NY, hb, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun x => ?_
    rw [← mul_assoc]
    exact mul_le_mul_left (hW x).2 _
  refine ⟨?_, hA _ _ _ b1 b2⟩
  refine ENNReal.rpow_lt_top_of_nonneg (by norm_num) (ne_top_of_le_ne_top ?_ b1)
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.add_ne_top.2 ⟨en_fin f, Y_fin f m hs hm1⟩)

end Pmo_187527_c2


theorem OMA.solution : type_of% @OMA.S_mo_187527_c2.main := Pmo_187527_c2.sol
