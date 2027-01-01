import OMAStatements.S_mo_366614_c2
import Mathlib

namespace W30G
open OMA.S_mo_366614_c2 Filter Topology Asymptotics
open scoped ContDiff

lemma stalk_iff {n k : ℕ} (f : (Fin n → ℂ) → (Fin k → ℂ)) (m : Fin n → ℂ) (hf : ContinuousAt f m) :
    HolNear f m ↔ ∀ φ ∈ stalk (f m), φ.compTendsto f hf ∈ stalk m := by
  constructor
  · rintro h _ ⟨g, hg, rfl⟩
    refine ⟨g ∘ f, ?_, rfl⟩
    filter_upwards [h, hf.eventually hg] with z h1 h2 using h2.comp z h1
  · intro h
    have h1 : ∀ i : Fin k, ∀ᶠ z in 𝓝 m, DifferentiableAt ℂ (fun z => f z i) z := by
      intro i
      obtain ⟨g, hg, he⟩ := h ((fun w : Fin k → ℂ => w i : (Fin k → ℂ) → ℂ) : Germ (𝓝 (f m)) ℂ)
        ⟨_, Eventually.of_forall fun z => differentiableAt_apply i z, rfl⟩
      have he' : (fun z => f z i) =ᶠ[𝓝 m] g := Germ.coe_eq.1 he
      filter_upwards [hg, he'.eventually_nhds] with z h1 h2
      exact h1.congr_of_eventuallyEq h2
    filter_upwards [eventually_all.2 h1] with z hz
    exact differentiableAt_pi.2 hz

/-- The flat function `exp (-1/|z|²)`. -/
noncomputable def fl (z : ℂ) : ℂ := ((expNegInvGlue (‖z‖ ^ 2) : ℝ) : ℂ)

lemma fl_zero : fl 0 = 0 := by simp [fl, expNegInvGlue.zero_of_nonpos]

lemma fl_smooth : ContDiff ℝ ∞ fl :=
  Complex.ofRealCLM.contDiff.comp (expNegInvGlue.contDiff.comp (contDiff_norm_sq ℝ))

lemma glue_le (x : ℝ) (hx : 0 ≤ x) (r : ℕ) : expNegInvGlue x ≤ r.factorial * x ^ r := by
  rcases hx.eq_or_lt with rfl | h
  · rw [expNegInvGlue.zero_of_nonpos le_rfl]; positivity
  · have h1 := Real.pow_div_factorial_le_exp (x := x⁻¹) (by positivity) r
    have h2 : expNegInvGlue x = (Real.exp x⁻¹)⁻¹ := by
      rw [expNegInvGlue, if_neg (not_le.2 h), Real.exp_neg]
    rw [h2]
    have h3 : (0 : ℝ) < x⁻¹ ^ r / r.factorial := by positivity
    refine (inv_anti₀ h3 h1).trans_eq ?_
    rw [inv_div, inv_pow, div_inv_eq_mul]

lemma fl_flat (r : ℕ) : fl =O[𝓝 0] fun z => ‖z‖ ^ r := by
  refine IsBigO.of_bound (r.factorial : ℝ) ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with z hz
  have hz' : ‖z‖ ≤ 1 := by simpa using (mem_ball_zero_iff.1 hz).le
  have h1 := glue_le (‖z‖ ^ 2) (by positivity) r
  rw [fl, Complex.norm_real, Real.norm_of_nonneg (expNegInvGlue.nonneg _), norm_pow, norm_norm]
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [← pow_mul]
  exact pow_le_pow_of_le_one (norm_nonneg _) hz' (by omega)

lemma fl_not_hol : ¬ HolNear fl 0 := by
  intro h
  have ha : AnalyticAt ℂ fl 0 := Complex.analyticAt_iff_eventually_differentiableAt.2 h
  rcases ha.eventually_constant_or_nhds_le_map_nhds with h1 | h1
  · obtain ⟨ε, hε, h2⟩ := Metric.eventually_nhds_iff.1 h1
    have h3 := h2 (y := ((ε / 2 : ℝ) : ℂ)) (by
      rw [dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (by positivity)]; linarith)
    rw [fl_zero, fl, Complex.ofReal_eq_zero] at h3
    have : 0 < expNegInvGlue (‖((ε / 2 : ℝ) : ℂ)‖ ^ 2) := by
      apply expNegInvGlue.pos_of_pos
      have : ((ε / 2 : ℝ) : ℂ) ≠ 0 := by
        rw [Ne, Complex.ofReal_eq_zero]; positivity
      positivity
    exact this.ne' h3
  · have h2 : Set.range fl ∈ 𝓝 (fl 0) := h1 (Filter.mem_map.2 (Filter.univ_mem' fun z => ⟨z, rfl⟩))
    rw [fl_zero] at h2
    obtain ⟨ε, hε, h3⟩ := Metric.mem_nhds_iff.1 h2
    obtain ⟨z, hz⟩ := h3 (show ((-(ε / 2) : ℝ) : ℂ) ∈ Metric.ball 0 ε by
      rw [mem_ball_zero_iff, Complex.norm_real, norm_neg, Real.norm_of_nonneg (by positivity)]; linarith)
    have := Complex.ofReal_injective hz
    have h4 := expNegInvGlue.nonneg (‖z‖ ^ 2)
    linarith

lemma first_order {n k : ℕ} (f : (Fin n → ℂ) → (Fin k → ℂ)) (U : Set (Fin n → ℂ)) (hU : IsOpen U) :
    DifferentiableOn ℂ f U ↔ DifferentiableOn ℝ f U ∧
      ∀ m ∈ U, ∀ v, fderiv ℝ f m (Complex.I • v) = Complex.I • fderiv ℝ f m v := by
  constructor
  · intro h
    refine ⟨h.restrictScalars ℝ, fun m hm v => ?_⟩
    have h1 := (h.differentiableAt (hU.mem_nhds hm)).hasFDerivAt
    rw [(h1.restrictScalars ℝ).fderiv]
    simp
  · rintro ⟨h1, h2⟩ m hm
    have h3 := (h1.differentiableAt (hU.mem_nhds hm)).hasFDerivAt
    let L : (Fin n → ℂ) →L[ℂ] (Fin k → ℂ) :=
      { toFun := fderiv ℝ f m
        map_add' := map_add _
        map_smul' := fun c v => by
          have e : ∀ {j : ℕ} (w : Fin j → ℂ), c • w = c.re • w + c.im • (Complex.I • w) := fun w => by
            funext i
            simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, Complex.real_smul]
            conv_lhs => rw [← Complex.re_add_im c]
            ring
          rw [RingHom.id_apply, e v, map_add, map_smul, map_smul, h2 m hm v, ← e]
        cont := (fderiv ℝ f m).continuous }
    have h4 : HasFDerivAt f L m := hasFDerivAt_of_restrictScalars ℝ h3 (by ext; rfl)
    exact h4.differentiableAt.differentiableWithinAt

end W30G

open OMA.S_mo_366614_c2 W30G Filter Asymptotics Topology in
theorem OMA.solution : type_of% @OMA.S_mo_366614_c2.main := by
  refine ⟨fun n k f m hf => stalk_iff f m hf, ⟨fl, fl_smooth, fl_not_hol, fun g hg r => ?_⟩,
    fun n k f U hU => first_order f U hU⟩
  have h1 : (fun w => g w - g (fl 0)) =O[𝓝 (fl 0)] fun w => w - fl 0 := hg.self_of_nhds.isBigO_sub
  have h2 := h1.comp_tendsto fl_smooth.continuous.continuousAt.tendsto
  refine IsBigO.trans h2 ?_
  have : ((fun w => w - fl 0) ∘ fl) = fl := by funext z; simp [fl_zero]
  rw [this]
  exact fl_flat r
