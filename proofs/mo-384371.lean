import OMAStatements.S_mo_384371
import Mathlib
-- Credit: @pankajarm
open Real Set MeasureTheory

namespace OMA.H384371
open OMA.S_mo_384371

lemma side_cosh {r : ℝ} (hr : 0 ≤ r) : side (cosh r - 1) = sinh r := by
  unfold side
  have : (1 + (cosh r - 1)) ^ 2 - 1 = sinh r ^ 2 := by
    have := cosh_sq r; nlinarith
  rw [this, Real.sqrt_sq (sinh_nonneg_iff.mpr hr)]

lemma bij : Set.BijOn (fun r : ℝ => cosh r - 1) (Ioi 0) (Ioi 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro r hr
    have := (one_lt_cosh (x := r)).mpr (ne_of_gt hr)
    simp only [mem_Ioi] at *; linarith
  · intro r hr s hs h
    have h' : cosh r = cosh s := by simpa using h
    have := congrArg arcosh h'
    rwa [arcosh_cosh (le_of_lt hr), arcosh_cosh (le_of_lt hs)] at this
  · intro t ht
    simp only [mem_Ioi] at ht
    refine ⟨arcosh (1 + t), arcosh_pos (by linarith), ?_⟩
    simp only
    rw [cosh_arcosh (by linarith)]; ring

lemma cov (g : ℝ → ℝ) : (∫ t in Ioi (0 : ℝ), g t) =
      ∫ r in Ioi (0 : ℝ), sinh r * g (cosh r - 1) := by
  have h := integral_image_eq_integral_abs_deriv_smul (f := fun x => cosh x - 1)
    (f' := sinh) measurableSet_Ioi
    (fun x _ => ((hasDerivAt_cosh x).sub_const 1).hasDerivWithinAt) bij.injOn g
  rw [bij.image_eq] at h
  rw [h]
  refine setIntegral_congr_fun measurableSet_Ioi (fun r hr => ?_)
  simp only [smul_eq_mul]
  rw [abs_of_pos (sinh_pos_iff.mpr hr)]

lemma part_loss (r u : ℝ) (hr : 0 ≤ r) (hu : 0 ≤ u) (θ a : ℝ) :
      loss (cosh u - 1) a (cosh r - 1, θ) =
      cosh u * cosh r - sinh u * sinh r * cos (θ - a) - 1 := by
  unfold loss
  simp only
  rw [side_cosh hu, side_cosh hr]; ring

lemma loss_zero (a : ℝ) (z : Polar) : loss 0 a z = z.1 := by
  unfold loss side; simp

lemma int_exp {b : ℝ} (hb : 0 < b) : ∫ t in Ioi (0:ℝ), exp (-b * t) = 1 / b := by
  have := integral_rpow_mul_exp_neg_mul_Ioi (a := 1) one_pos hb
  simp only [sub_self, rpow_zero, one_mul, rpow_one, Gamma_one, mul_one] at this
  rw [← this]
  refine setIntegral_congr_fun measurableSet_Ioi (fun t _ => ?_)
  ring_nf

lemma int_texp {b : ℝ} (hb : 0 < b) : ∫ t in Ioi (0:ℝ), t * exp (-b * t) = (1 / b) ^ 2 := by
  have := integral_rpow_mul_exp_neg_mul_Ioi (a := 2) two_pos hb
  have h2 : Gamma 2 = 1 := by
    rw [show (2:ℝ) = ((1:ℕ):ℝ) + 1 by norm_num, Gamma_nat_eq_factorial]; simp
  rw [h2, mul_one] at this
  have e : ((2:ℝ) - 1) = 1 := by norm_num
  rw [e] at this
  simp only [rpow_one] at this
  rw [show ((1/b) ^ (2:ℝ)) = (1/b)^(2:ℕ) by exact_mod_cast rpow_natCast (1/b) 2] at this
  rw [← this]
  refine setIntegral_congr_fun measurableSet_Ioi (fun t _ => ?_)
  ring_nf

lemma ion_exp {b : ℝ} (hb : 0 < b) : IntegrableOn (fun t => exp (-b * t)) (Ioi (0:ℝ)) :=
  exp_neg_integrableOn_Ioi 0 hb

lemma ion_texp {b : ℝ} (hb : 0 < b) : IntegrableOn (fun t => t * exp (-b * t)) (Ioi (0:ℝ)) := by
  apply Integrable.of_integral_ne_zero
  rw [int_texp hb]; positivity

instance finIoc : IsFiniteMeasure (volume.restrict (Ioc (0:ℝ) (2 * π))) := by infer_instance

lemma fst_int {h : ℝ → ℝ} (hh : IntegrableOn h (Ioi (0:ℝ))) :
    Integrable (fun z : Polar => h z.1) area := by
  unfold area; exact hh.comp_fst _

lemma fst_eq (h : ℝ → ℝ) :
    ∫ z, h z.1 ∂area = 2 * π * ∫ t in Ioi (0:ℝ), h t := by
  unfold area
  rw [integral_fun_fst]
  simp [Measure.real, Real.volume_Ioc, smul_eq_mul]
  try (left; positivity)

lemma int_cos (a : ℝ) : ∫ θ in Ioc 0 (2 * π), cos (θ - a) = 0 := by
  rw [← intervalIntegral.integral_of_le (by positivity),
    intervalIntegral.integral_comp_sub_right (fun x => cos x), integral_cos]
  rw [sin_two_pi_sub, zero_sub, sin_neg]; ring


lemma gibbs_eq (v : ℝ) (z : Polar) :
    gibbs v z = (1 / (2 * π * v)) * exp (-(1 / v) * z.1) := rfl

lemma FE (k : ℝ) {b : ℝ} (hb : 0 < b) : Integrable (fun z : Polar => k * exp (-b * z.1)) area :=
  fst_int ((ion_exp hb).const_mul k)

lemma FTE (k : ℝ) {b : ℝ} (hb : 0 < b) :
    Integrable (fun z : Polar => k * (z.1 * exp (-b * z.1))) area :=
  fst_int ((ion_texp hb).const_mul k)

lemma IE (k : ℝ) {b : ℝ} (hb : 0 < b) :
    ∫ z, k * exp (-b * z.1) ∂area = 2 * π * (k * (1 / b)) := by
  have := fst_eq (fun t => k * exp (-b * t))
  rw [this, integral_const_mul, int_exp hb]

lemma ITE (k : ℝ) {b : ℝ} (hb : 0 < b) :
    ∫ z, k * (z.1 * exp (-b * z.1)) ∂area = 2 * π * (k * (1 / b) ^ 2) := by
  have := fst_eq (fun t => k * (t * exp (-b * t)))
  rw [this, integral_const_mul, int_texp hb]

lemma side_le {t : ℝ} (ht : 0 ≤ t) : side t ≤ 1 + t := by
  unfold side
  rw [Real.sqrt_le_left (by linarith)]
  linarith

lemma side_nn (t : ℝ) : 0 ≤ side t := Real.sqrt_nonneg _

lemma ion_side {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun t => side t * exp (-b * t)) (Ioi (0:ℝ)) := by
  refine Integrable.mono' ((ion_exp hb).add (ion_texp hb)) ?_ ?_
  · exact (Continuous.aestronglyMeasurable (by unfold side; fun_prop))
  · refine ae_restrict_of_forall_mem measurableSet_Ioi (fun t ht => ?_)
    simp only [mem_Ioi] at ht
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (side_nn t) (exp_pos _).le)]
    show side t * exp (-b * t) ≤ exp (-b * t) + t * exp (-b * t)
    have := side_le ht.le
    have he := (exp_pos (-b * t)).le
    nlinarith

lemma cos_int (a : ℝ) : IntegrableOn (fun θ => cos (θ - a)) (Ioc 0 (2 * π)) :=
  (continuous_cos.comp (continuous_id.sub continuous_const)).integrableOn_Ioc

lemma gibbs_integrable {v : ℝ} (hv : 0 < v) : Integrable (gibbs v) area :=
  FE (1 / (2 * π * v)) (b := 1 / v) (by positivity)

lemma gibbs_integral {v : ℝ} (hv : 0 < v) : ∫ z, gibbs v z ∂area = 1 := by
  simp only [gibbs_eq]
  rw [IE _ (by positivity)]
  field_simp

lemma tgibbs_e (v : ℝ) : (fun z : Polar => z.1 * gibbs v z) =
      fun z : Polar => (1 / (2 * π * v)) * (z.1 * exp (-(1 / v) * z.1)) := by
  funext z; simp only [gibbs_eq]; ring

lemma tgibbs_integrable {v : ℝ} (hv : 0 < v) : Integrable (fun z : Polar => z.1 * gibbs v z) area := by
  rw [tgibbs_e]; exact FTE _ (by positivity)

lemma tgibbs_integral {v : ℝ} (hv : 0 < v) : ∫ z, z.1 * gibbs v z ∂area = v := by
  rw [tgibbs_e, ITE _ (by positivity)]
  field_simp

lemma prod_cos {K : ℝ → ℝ} (hK : IntegrableOn K (Ioi (0:ℝ))) (a : ℝ) :
    Integrable (fun z : Polar => K z.1 * cos (z.2 - a)) area ∧
    ∫ z, K z.1 * cos (z.2 - a) ∂area = 0 := by
  unfold area
  refine ⟨Integrable.mul_prod (f := K) (g := fun θ => cos (θ - a)) hK (cos_int a), ?_⟩
  rw [integral_prod_mul (f := K) (g := fun θ => cos (θ - a)), int_cos, mul_zero]

lemma loss_gibbs {v : ℝ} (hv : 0 < v) (s a : ℝ) :
    Integrable (fun z => loss s a z * gibbs v z) area ∧
    ∫ z, loss s a z * gibbs v z ∂area = s + (1 + s) * v := by
  set c := 1 / (2 * π * v)
  set b := 1 / v
  have hb : 0 < b := by positivity
  have e : (fun z => loss s a z * gibbs v z) = fun z : Polar =>
      ((c * s) * exp (-b * z.1) + (c * (1 + s)) * (z.1 * exp (-b * z.1)))
      - ((c * side s) * (side z.1 * exp (-b * z.1))) * cos (z.2 - a) := by
    funext z; simp only [loss, gibbs_eq]; ring
  have h1 := FE (c * s) hb
  have h2 := FTE (c * (1 + s)) hb
  have h3 := prod_cos ((ion_side hb).const_mul (c * side s)) a
  have h12 : Integrable (fun z : Polar =>
      (c * s) * exp (-b * z.1) + (c * (1 + s)) * (z.1 * exp (-b * z.1))) area := h1.add h2
  rw [e]
  refine ⟨h12.sub h3.1, ?_⟩
  rw [integral_sub h12 h3.1, integral_add h1 h2, h3.2, IE _ hb, ITE _ hb]
  simp only [c, b]
  field_simp
  ring

lemma log_gibbs {v : ℝ} (hv : 0 < v) (z : Polar) :
    log (gibbs v z) = -(log (2 * π * v) + (1 / v) * z.1) := by
  rw [gibbs_eq, log_mul (by positivity) (exp_pos _).ne', log_exp, one_div, log_inv]
  ring

lemma info_gibbs {v : ℝ} (hv : 0 < v) :
    Integrable (info (gibbs v)) area ∧
    ∫ z, info (gibbs v) z ∂area = 1 + log (2 * π * v) := by
  set c := 1 / (2 * π * v)
  set b := 1 / v
  set L := log (2 * π * v)
  have hb : 0 < b := by positivity
  have e : info (gibbs v) = fun z : Polar =>
      (c * L) * exp (-b * z.1) + (c * b) * (z.1 * exp (-b * z.1)) := by
    funext z; simp only [info]; rw [log_gibbs hv]; simp only [gibbs_eq]; ring
  have h1 := FE (c * L) hb
  have h2 := FTE (c * b) hb
  rw [e]
  refine ⟨h1.add h2, ?_⟩
  rw [integral_add h1 h2, IE _ hb, ITE _ hb]
  simp only [c, b]
  field_simp
  ring


lemma ptwise {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    -(x * log x) ≤ y - x - x * log y ∧ (-(x * log x) = y - x - x * log y ↔ x = y) := by
  rcases hx.lt_or_eq with hx | hx
  · have key : -(x * log x) - (y - x - x * log y) = x * (log (y / x) - (y / x - 1)) := by
      rw [log_div hy.ne' hx.ne']; field_simp; ring
    have hl := log_le_sub_one_of_pos (div_pos hy hx)
    refine ⟨by nlinarith, ?_⟩
    constructor
    · intro h
      by_contra hne
      have hne' : y / x ≠ 1 := by
        intro h1; rw [div_eq_one_iff_eq hx.ne'] at h1; exact hne h1.symm
      have := log_lt_sub_one_of_pos (div_pos hy hx) hne'
      have : x * (log (y / x) - (y / x - 1)) < 0 := mul_neg_of_pos_of_neg hx (by linarith)
      linarith
    · rintro rfl; ring
  · subst hx
    simp only [log_zero, mul_zero, neg_zero, sub_zero, zero_mul]
    exact ⟨hy.le, trivial⟩

lemma f_part {v : ℝ} (hv : 0 < v) (f : Polar → ℝ) (hf : admissible v f) :
      Integrable (fun z => max (info f z) 0) area ∧
      (Integrable (info f) area →
        (∫ z, info f z ∂area) ≤ 1 + log (2 * π * v) ∧
        ((∫ z, info f z ∂area) = 1 + log (2 * π * v) ↔ f =ᵐ[area] gibbs v)) := by
  obtain ⟨hpos, hfi, hf1, htfi, htf, -⟩ := hf
  set G := gibbs v
  set L := log (2 * π * v)
  have hG : ∀ z, 0 < G z := fun z => by simp only [G, gibbs_eq]; positivity
  set R : Polar → ℝ := fun z => G z - f z - f z * log (G z)
  have hRe : R = fun z => G z - f z + L * f z + (1 / v) * (z.1 * f z) := by
    funext z; simp only [R, G]; rw [log_gibbs hv]; ring
  have hRi : Integrable R area := by
    rw [hRe]
    exact (((gibbs_integrable hv).sub hfi).add (hfi.const_mul L)).add (htfi.const_mul (1 / v))
  have hRint : ∫ z, R z ∂area = 1 + L := by
    rw [hRe, integral_add, integral_add, integral_sub, integral_const_mul, integral_const_mul,
      gibbs_integral hv, hf1, htf]
    · field_simp; ring
    · exact gibbs_integrable hv
    · exact hfi
    · exact (gibbs_integrable hv).sub hfi
    · exact hfi.const_mul L
    · exact ((gibbs_integrable hv).sub hfi).add (hfi.const_mul L)
    · exact htfi.const_mul (1 / v)
  have hle : ∀ᵐ z ∂area, info f z ≤ R z := by
    filter_upwards [hpos] with z hz
    exact (ptwise hz (hG z)).1
  have hmeas : AEStronglyMeasurable (info f) area := by
    have h1 := hfi.aemeasurable
    have : AEMeasurable (fun z => -(f z * log (f z))) area :=
      (h1.mul (measurable_log.comp_aemeasurable h1)).neg
    exact this.aestronglyMeasurable
  refine ⟨?_, ?_⟩
  · refine Integrable.mono' hRi.abs ?_ ?_
    · exact (hmeas.aemeasurable.max aemeasurable_const).aestronglyMeasurable
    · filter_upwards [hle] with z hz
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      exact max_le (hz.trans (le_abs_self _)) (abs_nonneg _)
  · intro hI
    have hmono : ∫ z, info f z ∂area ≤ ∫ z, R z ∂area := integral_mono_ae hI hRi hle
    refine ⟨hRint ▸ hmono, ?_⟩
    constructor
    · intro heq
      have h0 : ∫ z, (R z - info f z) ∂area = 0 := by
        rw [integral_sub hRi hI, hRint, heq]; ring
      have hnn : 0 ≤ᵐ[area] fun z => R z - info f z := by
        filter_upwards [hle] with z hz; simp only [Pi.zero_apply]; linarith
      have := (integral_eq_zero_iff_of_nonneg_ae hnn (hRi.sub hI)).mp h0
      filter_upwards [this, hpos] with z hz hz2
      simp only [Pi.zero_apply] at hz
      exact ((ptwise hz2 (hG z)).2).mp (by simp only [info] at hz; simp only [R] at hz; linarith)
    · intro hae
      have : info f =ᵐ[area] info G := by
        filter_upwards [hae] with z hz; simp only [info, hz]
      rw [integral_congr_ae this, (info_gibbs hv).2]

theorem sol : type_of% @OMA.S_mo_384371.main := by
  refine ⟨fun r hr => ⟨side_cosh hr, (hasDerivAt_cosh r).sub_const 1⟩, bij, cov, part_loss,
    loss_zero, fun v hv => ?_⟩
  refine ⟨⟨Filter.Eventually.of_forall (fun z => by simp only [gibbs_eq]; positivity),
    gibbs_integrable hv, gibbs_integral hv, tgibbs_integrable hv, tgibbs_integral hv,
    fun s hs a => ⟨(loss_gibbs hv s a).1, ?_⟩⟩, fun s hs a => ?_, (info_gibbs hv).1,
    (info_gibbs hv).2, fun f hf => f_part hv f hf⟩
  · rw [(loss_gibbs hv s a).2]; nlinarith
  · rw [(loss_gibbs hv s a).2]; nlinarith

end OMA.H384371

theorem OMA.solution : type_of% @OMA.S_mo_384371.main := OMA.H384371.sol
