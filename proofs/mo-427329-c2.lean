import OMAStatements.S_mo_427329_c2
import Mathlib

namespace W28h
open OMA.S_mo_427329_c2 MeasureTheory Filter Topology
open scoped FourierTransform

/-- The exponential `e^(-2πis)`. -/
noncomputable def E (s : ℝ) : ℂ := Complex.exp (((-2 * Real.pi * s : ℝ) : ℂ) * Complex.I)

lemma E_add (s t : ℝ) : E (s + t) = E s * E t := by
  unfold E; rw [← Complex.exp_add]; congr 1; push_cast; ring

lemma E_cont : Continuous E := by unfold E; fun_prop

lemma ft (f : ℝ → ℂ) (w : ℝ) : 𝓕 f w = ∫ v, E (v * w) * f v := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  simp only [smul_eq_mul, E, mul_assoc]

/-- A continuous integrable function whose Fourier transform vanishes off a point is zero. -/
lemma inj {f : ℝ → ℂ} (hf : Continuous f) (hi : Integrable f) (h : ∀ w ≠ 0, 𝓕 f w = 0) : f = 0 := by
  have h0 : 𝓕 f =ᵐ[volume] (0 : ℝ → ℂ) := by
    have : ∀ᵐ w : ℝ, w ≠ 0 := by
      rw [ae_iff]; simp
    filter_upwards [this] with w hw using h w hw
  have h1 : Integrable (𝓕 f) := (integrable_zero ℝ ℂ volume).congr h0.symm
  rw [← hf.fourierInv_fourier_eq hi h1]
  ext w
  rw [Real.fourierInv_eq]
  rw [integral_congr_ae (g := fun _ => (0 : ℂ))]
  · simp
  · filter_upwards [h0] with v hv
    rw [hv]; simp

/-- The shear `(b, t) ↦ (t, m t + b)`. -/
def shear (m : ℝ) : ℝ × ℝ ≃ₜ ℝ × ℝ where
  toFun p := (p.2, m * p.2 + p.1)
  invFun q := (q.2 - m * q.1, q.1)
  left_inv p := by ext <;> simp
  right_inv q := by ext <;> simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

lemma slice (f : ℝ × ℝ → ℝ) (hf : Continuous f) (hs : HasCompactSupport f)
    (h0 : ∀ m b, ∫ t, f (t, m * t + b) = 0) (ξ m : ℝ) :
    ∫ t, E (-(m * ξ) * t) * ∫ y, E (y * ξ) * (f (t, y) : ℂ) = 0 := by
  have h1 : ∫ b, ∫ t, E (b * ξ) * (f (t, m * t + b) : ℂ) = 0 := by
    have : ∀ b, ∫ t, E (b * ξ) * (f (t, m * t + b) : ℂ) = 0 := by
      intro b
      rw [integral_const_mul, integral_complex_ofReal, h0]; simp
    simp [this]
  have hc : HasCompactSupport (f ∘ shear m) := hs.comp_homeomorph (shear m)
  have hint : Integrable (Function.uncurry fun b t : ℝ => E (b * ξ) * (f (t, m * t + b) : ℂ))
      (volume.prod volume) := by
    apply Continuous.integrable_of_hasCompactSupport
    · have := E_cont
      fun_prop
    · have h2 : HasCompactSupport (fun p : ℝ × ℝ => ((f ∘ shear m) p : ℂ)) :=
        hc.comp_left (g := fun x : ℝ => (x : ℂ)) (by simp)
      exact h2.mul_left
  rw [integral_integral_swap hint] at h1
  rw [← h1]
  apply integral_congr_ae
  refine Eventually.of_forall fun t => ?_
  change E (-(m * ξ) * t) * ∫ y, E (y * ξ) * (f (t, y) : ℂ) = ∫ b, E (b * ξ) * (f (t, m * t + b) : ℂ)
  rw [← integral_add_left_eq_self (fun y => E (y * ξ) * (f (t, y) : ℂ)) (m * t), ← integral_const_mul]
  congr 1
  ext b
  rw [← mul_assoc, ← E_add]
  congr 2
  ring

lemma bounded_support {f : ℝ × ℝ → ℝ} (hs : HasCompactSupport f) :
    ∃ R > 0, ∀ x y, f (x, y) ≠ 0 → |x| ≤ R ∧ |y| ≤ R := by
  obtain ⟨R, hR⟩ := hs.isCompact.isBounded.subset_closedBall 0
  refine ⟨max R 1, by positivity, fun x y h => ?_⟩
  have h1 := hR (subset_tsupport _ h)
  rw [mem_closedBall_zero_iff, Prod.norm_def] at h1
  simp only [Real.norm_eq_abs] at h1
  have h2 := le_max_left R 1
  exact ⟨(le_max_left _ _).trans (h1.trans h2), (le_max_right _ _).trans (h1.trans h2)⟩

/-- A continuous compactly supported function with zero integral over all lines `y = m x + b` is zero. -/
lemma radon (f : ℝ × ℝ → ℝ) (hf : Continuous f) (hs : HasCompactSupport f)
    (h0 : ∀ m b, ∫ t, f (t, m * t + b) = 0) : f = 0 := by
  obtain ⟨R, hR, hb⟩ := bounded_support hs
  have sec : ∀ x, HasCompactSupport (fun y => (f (x, y) : ℂ)) := by
    intro x
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R))
    intro y hy
    have : f (x, y) ≠ 0 := by simpa using hy
    exact abs_le.1 (hb x y this).2
  have secc : ∀ x, Continuous (fun y => (f (x, y) : ℂ)) := fun x => by fun_prop
  let G : ℝ → ℝ → ℂ := fun ξ x => ∫ y, E (y * ξ) * (f (x, y) : ℂ)
  have hGs : ∀ ξ, HasCompactSupport (G ξ) := by
    intro ξ
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R))
    intro x hx
    by_contra hx'
    apply hx
    have : ∀ y, f (x, y) = 0 := by
      intro y
      by_contra h
      exact hx' (abs_le.1 (hb x y h).1)
    simp [G, this]
  have hGc : ∀ ξ, Continuous (G ξ) := by
    intro ξ
    have h1 : G ξ = fun x => ∫ y in Set.Icc (-R) R, E (y * ξ) * (f (x, y) : ℂ) := by
      ext x
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro y hy
      have : f (x, y) = 0 := by
        by_contra h
        exact hy (abs_le.1 (hb x y h).2)
      simp [this]
    rw [h1]
    apply continuous_parametric_integral_of_continuous _ isCompact_Icc
    have := E_cont
    fun_prop
  have hG0 : ∀ ξ ≠ 0, G ξ = 0 := by
    intro ξ hξ
    apply inj (hGc ξ) ((hGc ξ).integrable_of_hasCompactSupport (hGs ξ))
    intro η _
    rw [ft, ← slice f hf hs h0 ξ (-(η / ξ))]
    congr 1
    ext t
    congr 2
    field_simp
  ext ⟨x, y⟩
  have h2 : (fun y => (f (x, y) : ℂ)) = 0 := by
    apply inj (secc x) ((secc x).integrable_of_hasCompactSupport (sec x))
    intro ξ hξ
    rw [ft]
    exact congrFun (hG0 ξ hξ) x
  have h3 := congrFun h2 y
  simpa using h3

theorem compact (f : ℝ × ℝ → ℝ) (hf : Continuous f) (hs : HasCompactSupport f)
    (ha : ∀ p, AnalyticAt ℝ (integralOverX f) p) : f = 0 := by
  obtain ⟨R, hR, hb⟩ := bounded_support hs
  have hz : integralOverX f =ᶠ[𝓝 ((0 : ℝ), 2 * R + 1)] 0 := by
    have h1 : ∀ᶠ p : ℝ × ℝ in 𝓝 ((0 : ℝ), 2 * R + 1), |p.1| < 1 ∧ 2 * R < p.2 := by
      have c1 : Continuous fun p : ℝ × ℝ => |p.1| := by fun_prop
      have t1 := c1.tendsto ((0 : ℝ), 2 * R + 1)
      have t2 := (continuous_snd (X := ℝ) (Y := ℝ)).tendsto ((0 : ℝ), 2 * R + 1)
      exact (t1.eventually_lt_const (by simp)).and (t2.eventually_const_lt (by simp))
    filter_upwards [h1] with p hp
    have h2 : ∀ t, f (t, p.1 * t + p.2) = 0 := by
      intro t
      by_contra h
      obtain ⟨h3, h4⟩ := hb _ _ h
      have h5 : |p.1 * t| ≤ R := by
        rw [abs_mul]
        calc |p.1| * |t| ≤ 1 * |t| := mul_le_mul_of_nonneg_right hp.1.le (abs_nonneg _)
          _ ≤ R := by linarith
      have h6 := (abs_le.1 h5).1
      have h7 := (abs_le.1 h4).2
      linarith [hp.2]
    simp [integralOverX, h2]
  have hall := AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero (𝕜 := ℝ) (U := Set.univ)
    (fun p _ => ha p) isPreconnected_univ (Set.mem_univ _) hz
  apply radon f hf hs
  intro m b
  have h1 := hall (Set.mem_univ (m, b))
  have h2 : Real.sqrt (1 + m ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  exact (mul_eq_zero.1 h1).resolve_left h2

theorem products (g h : ℝ → ℝ) (hg : ∫ t, g t ≠ 0) (hh : ∫ t, h t ≠ 0)
    (hx : ∀ p, AnalyticAt ℝ (integralOverX fun z => g z.1 * h z.2) p)
    (hy : ∀ p, AnalyticAt ℝ (integralOverY fun z => g z.1 * h z.2) p) (p : ℝ × ℝ) :
    AnalyticAt ℝ (fun z : ℝ × ℝ => g z.1 * h z.2) p := by
  have e1 : ∀ b, integralOverX (fun z => g z.1 * h z.2) (0, b) = (∫ t, g t) * h b := by
    intro b; simp [integralOverX, integral_mul_const]
  have e2 : ∀ b, integralOverY (fun z => g z.1 * h z.2) (0, b) = g b * ∫ t, h t := by
    intro b; simp [integralOverY, integral_const_mul]
  have i2 : AnalyticAt ℝ (fun z : ℝ × ℝ => ((0 : ℝ), z.2)) p := analyticAt_const.prod analyticAt_snd
  have i1 : AnalyticAt ℝ (fun z : ℝ × ℝ => ((0 : ℝ), z.1)) p := analyticAt_const.prod analyticAt_fst
  have a1 := (hx (0, p.2)).comp_of_eq i2 rfl
  have a2 := (hy (0, p.1)).comp_of_eq i1 rfl
  have a3 := (a2.mul a1).mul (analyticAt_const (v := ((∫ t, h t) * ∫ t, g t)⁻¹))
  refine a3.congr (Eventually.of_forall fun z => ?_)
  simp only [Pi.mul_apply, Function.comp_apply, e1, e2]
  field_simp

end W28h

theorem OMA.solution : type_of% @OMA.S_mo_427329_c2.main := by
  exact ⟨W28h.compact, W28h.products⟩
