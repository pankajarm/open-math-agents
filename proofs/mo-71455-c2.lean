import OMAStatements.S_mo_71455_c2
import Mathlib

namespace MO71455
open Set Metric Filter Topology MeasureTheory OMA.S_mo_71455_c2

/-- the normalized Poisson kernel -/
noncomputable def P (z : ℂ) (θ : ℝ) : ℝ := (1 - ‖z‖ ^ 2) / (2 * Real.pi * ‖z - (Circle.exp θ : ℂ)‖ ^ 2)

/-- the disc automorphism -/
noncomputable def φ (w t : ℂ) : ℂ := (t - w) / (1 - starRingEnd ℂ w * t)

lemma G_eq (h : Circle → Circle) (z w : ℂ) :
    G h z w = ∫ θ in (0 : ℝ)..2 * Real.pi, φ w (h (Circle.exp θ)) * (P z θ : ℂ) := rfl

lemma cz (c : Circle) (z : ℂ) : ‖(c : ℂ) * z‖ = ‖z‖ := by rw [norm_mul, Circle.norm_coe, one_mul]

lemma dist_pos {z : ℂ} (hz : ‖z‖ < 1) (θ : ℝ) : 0 < ‖z - (Circle.exp θ : ℂ)‖ := by
  rw [norm_pos_iff, sub_ne_zero]
  rintro rfl
  simp at hz

lemma P_nonneg {z : ℂ} (hz : ‖z‖ < 1) (θ : ℝ) : 0 ≤ P z θ := by
  have := norm_nonneg z
  have h1 : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith
  exact div_nonneg h1 (by positivity)

lemma P_cont {z : ℂ} (hz : ‖z‖ < 1) : Continuous (P z) := by
  unfold P
  refine continuous_const.div (by fun_prop) fun θ => ?_
  have := dist_pos hz θ
  positivity

lemma den_ne {w t : ℂ} (hw : ‖w‖ < 1) (ht : ‖t‖ ≤ 1) : 1 - starRingEnd ℂ w * t ≠ 0 := by
  intro h
  have h1 : starRingEnd ℂ w * t = 1 := (sub_eq_zero.1 h).symm
  have h2 := congrArg norm h1
  rw [norm_mul, RCLike.norm_conj, norm_one] at h2
  nlinarith [norm_nonneg w, norm_nonneg t]

lemma key_id (w t : ℂ) : ‖1 - starRingEnd ℂ w * t‖ ^ 2 - ‖t - w‖ ^ 2 = (1 - ‖w‖ ^ 2) * (1 - ‖t‖ ^ 2) := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp; ring

lemma φ_norm {w : ℂ} (hw : ‖w‖ < 1) (t : Circle) : ‖φ w t‖ = 1 := by
  have h := key_id w t
  rw [Circle.norm_coe] at h
  have h1 : 0 < ‖1 - starRingEnd ℂ w * (t : ℂ)‖ := norm_pos_iff.2 (den_ne hw (Circle.norm_coe t).le)
  rw [φ, norm_div, div_eq_one_iff_eq h1.ne']
  have : ‖(t : ℂ) - w‖ ^ 2 = ‖1 - starRingEnd ℂ w * (t : ℂ)‖ ^ 2 := by linarith
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 this

lemma φ_cont {w : ℂ} (hw : ‖w‖ < 1) {h : Circle → Circle} (hh : Continuous h) :
    Continuous fun θ : ℝ => φ w (h (Circle.exp θ)) := by
  unfold φ
  exact Continuous.div (by fun_prop) (by fun_prop) fun θ => den_ne hw (Circle.norm_coe _).le

/-- Poisson formula for holomorphic functions, in the present normalization -/
lemma poisson {f : ℂ → ℂ} (hf : DiffContOnCl ℂ f (ball 0 1)) {z : ℂ} (hz : ‖z‖ < 1) :
    ∫ θ in (0 : ℝ)..2 * Real.pi, f (Circle.exp θ) * (P z θ : ℂ) = f z := by
  have h := hf.circleAverage_poissonKernel_smul' (w := z) (by simpa using hz)
  rw [Real.circleAverage_def, ← intervalIntegral.integral_smul] at h
  rw [← h]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  have e : circleMap 0 1 θ = (Circle.exp θ : ℂ) := by simp [circleMap]
  simp only [e, sub_zero, Circle.norm_coe, one_pow, P, Complex.real_smul]
  rw [norm_sub_rev z]
  have h1 : ((‖(Circle.exp θ : ℂ) - z‖ : ℝ) : ℂ) ≠ 0 := by
    have := dist_pos hz θ
    rw [norm_sub_rev] at this
    exact_mod_cast this.ne'
  have h2 : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  field_simp

lemma P_int {z : ℂ} (hz : ‖z‖ < 1) : ∫ θ in (0 : ℝ)..2 * Real.pi, P z θ = 1 := by
  have h := poisson (f := fun _ => 1) diffContOnCl_const hz
  simp only [one_mul] at h
  rw [intervalIntegral.integral_ofReal] at h
  exact_mod_cast h

/-! ### the two boundary limits -/

/-- for fixed `z`, `G(z, r a) → -a` as `r → 1` -/
lemma limit_w (h : Circle ≃ₜ Circle) {z : ℂ} (hz : ‖z‖ < 1) :
    Tendsto (fun r : ℝ => G h z (r * (h 1 : ℂ))) (𝓝[<] 1) (𝓝 (-(h 1 : ℂ))) := by
  have e : (-(h 1 : ℂ)) = ∫ θ in (0 : ℝ)..2 * Real.pi, -(h 1 : ℂ) * (P z θ : ℂ) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal, P_int hz]; simp
  rw [e]
  have hr : ∀ᶠ r : ℝ in 𝓝[<] 1, 0 < r ∧ r < 1 := by
    have : Ioo (0 : ℝ) 1 ∈ 𝓝[<] 1 := Ioo_mem_nhdsLT one_pos
    exact this
  have hn : ∀ r : ℝ, 0 < r → r < 1 → ‖(r * (h 1 : ℂ))‖ < 1 := fun r h0 h1 => by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg h0.le]; exact h1
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (P z) ?_ ?_ ?_ ?_
  · filter_upwards [hr] with r hr
    have h1 := φ_cont (hn r hr.1 hr.2) h.continuous
    exact (h1.mul (Complex.continuous_ofReal.comp (P_cont hz))).aestronglyMeasurable
  · filter_upwards [hr] with r hr
    refine Eventually.of_forall fun θ _ => ?_
    have := φ_norm (hn r hr.1 hr.2) (h (Circle.exp θ))
    unfold φ at this
    rw [norm_mul, this, one_mul, Complex.norm_real]
    exact (Real.norm_of_nonneg (P_nonneg hz θ)).le
  · exact (P_cont hz).intervalIntegrable _ _
  · have h0 : ∀ᵐ θ : ℝ, θ ≠ 2 * Real.pi := by simp [ae_iff, measure_singleton]
    filter_upwards [h0] with θ hθ hmem
    rw [uIoc_of_le (by positivity)] at hmem
    have hne : (h (Circle.exp θ)) ≠ h 1 := by
      intro heq
      have h2 : Circle.exp θ = Circle.exp 0 := by rw [Circle.exp_zero]; exact h.injective heq
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h2
      have hpi := Real.pi_pos
      have m0 : (0 : ℝ) < m := by nlinarith [hmem.1]
      have m1 : (m : ℝ) < 1 := by nlinarith [lt_of_le_of_ne hmem.2 hθ]
      have : 0 < m := by exact_mod_cast m0
      have : m < 1 := by exact_mod_cast m1
      omega
    set t := h (Circle.exp θ)
    set a := h 1
    have haa : starRingEnd ℂ (a : ℂ) * a = 1 := by
      rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, Circle.norm_coe]; simp
    have hd : 1 - starRingEnd ℂ (a : ℂ) * t ≠ 0 := by
      intro h0
      apply hne
      have h1 : starRingEnd ℂ (a : ℂ) * t = starRingEnd ℂ (a : ℂ) * a := by rw [haa]; exact (sub_eq_zero.1 h0).symm
      have h2 : starRingEnd ℂ (a : ℂ) ≠ 0 := left_ne_zero_of_mul_eq_one haa
      exact Subtype.ext (mul_left_cancel₀ h2 h1)
    have hval : ((t : ℂ) - a) / (1 - starRingEnd ℂ (a : ℂ) * t) = -a := by
      rw [div_eq_iff hd]; linear_combination -(t : ℂ) * haa
    have hc : Tendsto (fun r : ℝ => ((t : ℂ) - r * a) / (1 - starRingEnd ℂ (r * a) * t)) (𝓝[<] 1)
        (𝓝 (((t : ℂ) - (1 : ℝ) * a) / (1 - starRingEnd ℂ ((1 : ℝ) * a) * t))) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds (ContinuousAt.tendsto ?_)
      refine ContinuousAt.div (by fun_prop) ?_ (by simpa using hd)
      have : Continuous fun r : ℝ => starRingEnd ℂ ((r : ℂ) * a) := by
        exact Complex.continuous_conj.comp (by fun_prop)
      exact (continuous_const.sub (this.mul continuous_const)).continuousAt
    rw [Complex.ofReal_one, one_mul, hval] at hc
    exact hc.mul_const _

/-- for fixed `w = r a`, `G(ρ, w) → φ_w(a) = a` as `ρ → 1` -/
lemma limit_z (h : Circle ≃ₜ Circle) {w : ℂ} (hw : ‖w‖ < 1) :
    Tendsto (fun ρ : ℝ => G h ρ w) (𝓝[<] 1) (𝓝 (φ w (h 1))) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  -- continuity of the boundary function at 1
  have hc : Continuous fun t : Circle => φ w (h t) := by
    unfold φ
    exact Continuous.div (by fun_prop) (by fun_prop) fun t => den_ne hw (Circle.norm_coe _).le
  obtain ⟨δ, hδ, H⟩ := Metric.continuous_iff.1 hc 1 (ε / 2) (by positivity)
  have hsmall : ∀ᶠ ρ : ℝ in 𝓝[<] 1, 2 * (1 - ρ ^ 2) * (4 / δ ^ 2) < ε / 2 := by
    have : Tendsto (fun ρ : ℝ => 2 * (1 - ρ ^ 2) * (4 / δ ^ 2)) (𝓝[<] 1) (𝓝 (2 * (1 - 1 ^ 2) * (4 / δ ^ 2))) :=
      tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto (by fun_prop) 1)
    refine this.eventually (gt_mem_nhds ?_)
    simpa using hε
  have hnear : ∀ᶠ ρ : ℝ in 𝓝[<] 1, 1 - δ / 2 < ρ :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id |>.eventually (lt_mem_nhds (by linarith))
  have h01 : ∀ᶠ ρ : ℝ in 𝓝[<] 1, 0 < ρ ∧ ρ < 1 := by
    have : Ioo (0 : ℝ) 1 ∈ 𝓝[<] 1 := Ioo_mem_nhdsLT one_pos
    exact this
  filter_upwards [hsmall, hnear, h01] with ρ h1 h2 h3
  have hρ : ‖(ρ : ℂ)‖ < 1 := by simpa [abs_of_pos h3.1] using h3.2
  have hρn : ‖(ρ : ℂ)‖ = ρ := by simp [abs_of_pos h3.1]
  have hPc := P_cont hρ
  have e0 : φ w (h 1) = ∫ θ in (0 : ℝ)..2 * Real.pi, φ w (h 1) * (P ρ θ : ℂ) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal, P_int hρ]; simp
  have hφc := φ_cont hw h.continuous
  have hsq : 0 ≤ 1 - ρ ^ 2 := by nlinarith
  have hbd : ∀ θ : ℝ, ‖(φ w (h (Circle.exp θ)) - φ w (h 1)) * (P ρ θ : ℂ)‖ ≤
      ε / 2 * P ρ θ + 2 * (1 - ρ ^ 2) * (4 / δ ^ 2) / (2 * Real.pi) := by
    intro θ
    have hP := P_nonneg hρ θ
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hP]
    have hr : 0 ≤ 2 * (1 - ρ ^ 2) * (4 / δ ^ 2) / (2 * Real.pi) := by positivity
    by_cases hd : dist (Circle.exp θ) 1 < δ
    · have := (H _ hd).le
      rw [dist_eq_norm] at this
      have := mul_le_mul_of_nonneg_right this hP
      linarith
    · push Not at hd
      have hd' : δ ≤ ‖(Circle.exp θ : ℂ) - 1‖ := by
        have : dist (Circle.exp θ) 1 = dist (Circle.exp θ : ℂ) ((1 : Circle) : ℂ) := rfl
        rw [this, dist_eq_norm] at hd; simpa using hd
      have h5 : δ / 2 ≤ ‖(ρ : ℂ) - (Circle.exp θ : ℂ)‖ := by
        have h6 : ‖(Circle.exp θ : ℂ) - 1‖ ≤ ‖(ρ : ℂ) - (Circle.exp θ : ℂ)‖ + ‖(ρ : ℂ) - 1‖ := by
          have := norm_sub_le ((ρ : ℂ) - 1) ((ρ : ℂ) - (Circle.exp θ : ℂ))
          rw [sub_sub_sub_cancel_left] at this; linarith
        have h7 : ‖(ρ : ℂ) - 1‖ = 1 - ρ := by
          rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
          ring
        linarith
      have h8 : P ρ θ ≤ (1 - ρ ^ 2) * (4 / δ ^ 2) / (2 * Real.pi) := by
        unfold P
        rw [hρn]
        have h9 : (δ / 2) ^ 2 ≤ ‖(ρ : ℂ) - (Circle.exp θ : ℂ)‖ ^ 2 := pow_le_pow_left₀ (by positivity) h5 2
        have h10 : (1 - ρ ^ 2) / (2 * Real.pi * ‖(ρ : ℂ) - (Circle.exp θ : ℂ)‖ ^ 2) ≤
            (1 - ρ ^ 2) / (2 * Real.pi * (δ / 2) ^ 2) := by
          apply div_le_div_of_nonneg_left hsq (by positivity)
          exact mul_le_mul_of_nonneg_left h9 (by positivity)
        refine h10.trans (le_of_eq ?_)
        field_simp
        ring
      have h11 : ‖φ w (h (Circle.exp θ)) - φ w (h 1)‖ ≤ 2 := by
        refine (norm_sub_le _ _).trans ?_
        rw [φ_norm hw, φ_norm hw]; norm_num
      calc _ ≤ 2 * ((1 - ρ ^ 2) * (4 / δ ^ 2) / (2 * Real.pi)) := mul_le_mul h11 h8 hP (by norm_num)
        _ = 2 * (1 - ρ ^ 2) * (4 / δ ^ 2) / (2 * Real.pi) := by ring
        _ ≤ _ := by linarith [mul_nonneg (half_pos hε).le hP]
  have hPcc : Continuous fun θ => (P ρ θ : ℂ) := Complex.continuous_ofReal.comp hPc
  have i1 : IntervalIntegrable (fun θ => φ w (h (Circle.exp θ)) * (P ρ θ : ℂ)) volume 0 (2 * Real.pi) :=
    (hφc.mul hPcc).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun θ => φ w (h 1) * (P ρ θ : ℂ)) volume 0 (2 * Real.pi) :=
    (continuous_const.mul hPcc).intervalIntegrable _ _
  have i3 : IntervalIntegrable (fun θ => ε / 2 * P ρ θ) volume 0 (2 * Real.pi) :=
    (continuous_const.mul hPc).intervalIntegrable _ _
  have i4 : IntervalIntegrable (fun _ : ℝ => 2 * (1 - ρ ^ 2) * (4 / δ ^ 2) / (2 * Real.pi)) volume 0 (2 * Real.pi) :=
    continuous_const.intervalIntegrable _ _
  rw [dist_eq_norm, e0, G_eq, ← intervalIntegral.integral_sub i1 i2]
  simp only [← sub_mul]
  have hpi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  refine lt_of_le_of_lt (intervalIntegral.norm_integral_le_of_norm_le hpi (ae_of_all _ fun θ _ => hbd θ)
    (i3.add i4)) ?_
  rw [intervalIntegral.integral_add i3 i4, intervalIntegral.integral_const_mul, P_int hρ,
    intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_div_cancel₀ _ (by positivity)]
  linarith

lemma not_uc (h : Circle ≃ₜ Circle) : ¬ UniformContinuousOn (fun p : ℂ × ℂ => G h p.1 p.2) (D ×ˢ D) := by
  intro hu
  obtain ⟨δ, hδ, H⟩ := Metric.uniformContinuousOn_iff.1 hu (1 / 2) (by norm_num)
  set a := (h 1 : ℂ) with ha
  have ha1 : ‖a‖ = 1 := Circle.norm_coe _
  obtain ⟨r, hr0, hr1, hrδ⟩ : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ 1 - δ < r :=
    ⟨max (1 / 2) (1 - δ / 2), by positivity, by apply max_lt <;> linarith, lt_max_of_lt_right (by linarith)⟩
  have hn : ∀ s : ℝ, 0 < s → s < 1 → ‖(s * a)‖ < 1 := fun s h0 h1 => by
    rw [norm_mul, ha1, Complex.norm_real, Real.norm_of_nonneg h0.le]; linarith
  have key : ∀ z : ℂ, ‖z‖ < 1 → ‖G h z (r * a) - (-a)‖ ≤ 1 / 2 := by
    intro z hz
    have hl := (limit_w h hz).const_sub (G h z (r * a))
    refine le_of_tendsto hl.norm ?_
    have : Ioo r 1 ∈ 𝓝[<] (1 : ℝ) := Ioo_mem_nhdsLT hr1
    filter_upwards [this] with s hs
    have := H (z, r * a) ⟨by simpa using hz, by simpa using hn r hr0 hr1⟩ (z, s * a)
      ⟨by simpa using hz, by simpa using hn s (hr0.trans hs.1) hs.2⟩ (by
        rw [Prod.dist_eq, dist_self, dist_eq_norm, ← sub_mul, norm_mul, ha1, mul_one, ← Complex.ofReal_sub,
          Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith [hs.1])]
        exact max_lt hδ (by linarith [hs.2]))
    rw [dist_eq_norm] at this
    exact this.le
  have hv : φ (r * a) (h 1) = a := by
    have haa : starRingEnd ℂ a * a = 1 := by
      rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, ha1]; simp
    have h1 : (1 - (r : ℂ)) ≠ 0 := by
      rw [sub_ne_zero]; exact_mod_cast hr1.ne'
    unfold φ
    rw [← ha, map_mul, Complex.conj_ofReal, mul_assoc, haa, mul_one, div_eq_iff h1]; ring
  have hl := (limit_z h (hn r hr0 hr1)).sub_const (-a)
  rw [hv] at hl
  have h2 : ‖a - -a‖ ≤ 1 / 2 := by
    refine le_of_tendsto hl.norm ?_
    have : Ioo (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) := Ioo_mem_nhdsLT one_pos
    filter_upwards [this] with s hs
    exact key s (by simpa [abs_of_pos hs.1] using hs.2)
  rw [sub_neg_eq_add, ← two_mul, norm_mul, ha1] at h2
  norm_num at h2

lemma not_ext (h : Circle ≃ₜ Circle) :
    ¬ ∃ g : ℂ × ℂ → ℂ, ContinuousOn g (closedBall 0 1 ×ˢ closedBall 0 1) ∧ ∀ p ∈ D ×ˢ D, g p = G h p.1 p.2 := by
  rintro ⟨g, hg, hgG⟩
  have hc : IsCompact (closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1) :=
    (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have h1 := (hc.uniformContinuousOn_of_continuous hg).mono (prod_mono ball_subset_closedBall ball_subset_closedBall)
  exact not_uc h (h1.congr hgG)

/-- bounded `k`-th derivatives on a bounded convex open set give a Lipschitz function -/
lemma lip_of_bdd {f : ℂ × ℂ → ℂ} {U : Set (ℂ × ℂ)} (hU : IsOpen U) (hcv : Convex ℝ U) (hb : Bornology.IsBounded U)
    (k : ℕ) (hf : ContDiffOn ℝ (k + 1 : ℕ) f U) (M : ℝ) (hM : ∀ p ∈ U, ‖iteratedFDeriv ℝ (k + 1) f p‖ ≤ M) :
    UniformContinuousOn f U := by
  have hdiff : ∀ m ≤ k, ∀ p ∈ U, DifferentiableAt ℝ (iteratedFDeriv ℝ m f) p := by
    intro m hm p hp
    refine (hf.contDiffAt (hU.mem_nhds hp)).differentiableAt_iteratedFDeriv ?_
    exact_mod_cast Nat.lt_succ_of_le hm
  have hstep : ∀ j ≤ k, ∃ C : ℝ, ∀ p ∈ U, ‖iteratedFDeriv ℝ (k + 1 - j) f p‖ ≤ C := by
    intro j
    induction j with
    | zero => exact fun _ => ⟨M, hM⟩
    | succ j ih =>
      intro hj
      obtain ⟨C, hC⟩ := ih (by omega)
      rcases U.eq_empty_or_nonempty with rfl | ⟨q, hq⟩
      · exact ⟨0, by simp⟩
      obtain ⟨R, hR⟩ := Metric.isBounded_iff.1 hb
      have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC q hq)
      have e : k + 1 - j = (k + 1 - (j + 1)) + 1 := by omega
      refine ⟨‖iteratedFDeriv ℝ (k + 1 - (j + 1)) f q‖ + C * R, fun p hp => ?_⟩
      have := hcv.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := iteratedFDeriv ℝ (k + 1 - (j + 1)) f) (C := C)
        (fun x hx => hdiff _ (by omega) x hx) (fun x hx => by rw [norm_fderiv_iteratedFDeriv, ← e]; exact hC x hx) hq hp
      have h2 : ‖p - q‖ ≤ R := by rw [← dist_eq_norm]; exact hR hp hq
      have h3 := mul_le_mul_of_nonneg_left h2 hC0
      have h4 := norm_le_insert' (iteratedFDeriv ℝ (k + 1 - (j + 1)) f p) (iteratedFDeriv ℝ (k + 1 - (j + 1)) f q)
      linarith
  obtain ⟨C, hC⟩ := hstep k le_rfl
  rw [Nat.add_sub_cancel_left] at hC
  have hlip : LipschitzOnWith C.toNNReal f U := by
    refine hcv.lipschitzOnWith_of_nnnorm_fderiv_le (𝕜 := ℝ) (fun x hx => ?_) fun x hx => ?_
    · exact (hf.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
    · have h1 := hC x hx
      rw [norm_iteratedFDeriv_one] at h1
      rw [← NNReal.coe_le_coe, coe_nnnorm]
      exact h1.trans (Real.le_coe_toNNReal C)
  exact hlip.uniformContinuousOn

/-! ### rotations -/
lemma rot_formula (c : Circle) {z w : ℂ} (hz : z ∈ D) (hw : w ∈ D) :
    G (fun t => c * t) z w = (c * z - w) / (1 - starRingEnd ℂ w * (c * z)) := by
  have hw' : ‖w‖ < 1 := by simpa using hw
  have hf : DiffContOnCl ℂ (fun t : ℂ => (c * t - w) / (1 - starRingEnd ℂ w * (c * t))) (ball 0 1) := by
    have hd : DifferentiableOn ℂ (fun t : ℂ => (c * t - w) / (1 - starRingEnd ℂ w * (c * t))) (closedBall 0 1) := by
      refine DifferentiableOn.div (by fun_prop) (by fun_prop) fun t ht => den_ne hw' ?_
      rw [cz]; simpa using ht
    refine DifferentiableOn.diffContOnCl ?_
    rwa [closure_ball _ one_ne_zero]
  have := poisson hf (by simpa using hz)
  rw [← this]
  simp only [G, Circle.coe_mul, P]

lemma rot_deriv (c : Circle) {z w : ℂ} (hz : z ∈ D) (hw : w ∈ D) :
    HasDerivAt (fun z => G (fun t => c * t) z w)
      (c * (1 - starRingEnd ℂ w * w) / (1 - starRingEnd ℂ w * (c * z)) ^ 2) z := by
  have hw' : ‖w‖ < 1 := by simpa using hw
  have hz' : ‖z‖ < 1 := by simpa using hz
  have hd := den_ne hw' (t := c * z) ((cz c z).trans_le hz'.le)
  have h1 : HasDerivAt (fun z : ℂ => (c * z - w)) c z := by
    simpa using ((hasDerivAt_id z).const_mul (c : ℂ)).sub_const w
  have h2 : HasDerivAt (fun z : ℂ => 1 - starRingEnd ℂ w * (c * z)) (-(starRingEnd ℂ w * c)) z := by
    simpa using (((hasDerivAt_id z).const_mul (c : ℂ)).const_mul (starRingEnd ℂ w)).const_sub 1
  refine ((h1.div h2 hd).congr_deriv ?_).congr_of_eventuallyEq ?_
  · congr 1; ring
  · filter_upwards [isOpen_ball.mem_nhds hz] with y hy using rot_formula c hy hw

lemma rot_deriv_norm (c : Circle) {z w : ℂ} (hz : z ∈ D) (hw : w ∈ D) :
    ‖deriv (fun z => G (fun t => c * t) z w) z‖ = (1 - ‖w‖ ^ 2) / ‖1 - starRingEnd ℂ w * (c * z)‖ ^ 2 := by
  have hw' : ‖w‖ < 1 := by simpa using hw
  rw [(rot_deriv c hz hw).deriv, norm_div, norm_mul, Circle.norm_coe, one_mul, norm_pow]
  congr 1
  rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_of_nonneg]
  nlinarith [norm_nonneg w]

lemma lower (c : Circle) {z w : ℂ} (hz : z ∈ D) (hw : w ∈ D) :
    (1 - ‖w‖ ^ 2) / 4 ≤ ‖deriv (fun z => G (fun t => c * t) z w) z‖ := by
  have hw' : ‖w‖ < 1 := by simpa using hw
  have hz' : ‖z‖ < 1 := by simpa using hz
  have hd := den_ne hw' (t := c * z) ((cz c z).trans_le hz'.le)
  rw [rot_deriv_norm c hz hw]
  have h1 : ‖1 - starRingEnd ℂ w * (c * z)‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, RCLike.norm_conj, Circle.norm_coe, one_mul, norm_one]
    nlinarith [norm_nonneg w, norm_nonneg z]
  have h2 : 0 < ‖1 - starRingEnd ℂ w * (c * z)‖ := norm_pos_iff.2 hd
  apply div_le_div_of_nonneg_left (by nlinarith [norm_nonneg w]) (by positivity)
  nlinarith

lemma upper (c : Circle) {z : ℂ} (hz : z ∈ D) {ε : ℝ} (hε : 0 < ε) :
    ∃ w ∈ D, ‖deriv (fun z => G (fun t => c * t) z w) z‖ < ε := by
  have hz' : ‖z‖ < 1 := by simpa using hz
  have ht : Tendsto (fun r : ℝ => (1 - r ^ 2) / (1 - ‖z‖) ^ 2) (𝓝[<] 1) (𝓝 ((1 - 1 ^ 2) / (1 - ‖z‖) ^ 2)) :=
    tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto (by fun_prop) 1)
  have h1 := ht.eventually (gt_mem_nhds (show (1 - 1 ^ 2) / (1 - ‖z‖) ^ 2 < ε by simpa using hε))
  have h2 : Ioo (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) := Ioo_mem_nhdsLT one_pos
  obtain ⟨r, hr1, hr2⟩ := (h1.and h2).exists
  have hrn : ‖(r : ℂ)‖ = r := by simp [abs_of_pos hr2.1]
  have hrD : (r : ℂ) ∈ D := by rw [D, mem_ball_zero_iff, hrn]; exact hr2.2
  refine ⟨r, hrD, lt_of_le_of_lt ?_ hr1⟩
  rw [rot_deriv_norm c hz hrD, hrn]
  have h3 : 1 - ‖z‖ ≤ ‖1 - starRingEnd ℂ (r : ℂ) * (c * z)‖ := by
    have := norm_sub_norm_le (1 : ℂ) (starRingEnd ℂ (r : ℂ) * (c * z))
    rw [norm_mul, norm_mul, RCLike.norm_conj, Circle.norm_coe, one_mul, norm_one, hrn] at this
    nlinarith [norm_nonneg z, hr2.2]
  have h4 : 0 < 1 - ‖z‖ := by linarith
  apply div_le_div_of_nonneg_left (by nlinarith [hr2.1, hr2.2]) (by positivity)
  exact pow_le_pow_left₀ (by linarith) h3 2

lemma conj_mul_norm (a : ℂ) : starRingEnd ℂ a * a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
  rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]

lemma φ_lt_iff {w ζ : ℂ} (hζ : ‖ζ‖ < 1) (hd : 1 - starRingEnd ℂ w * ζ ≠ 0) :
    ‖(ζ - w) / (1 - starRingEnd ℂ w * ζ)‖ < 1 ↔ ‖w‖ < 1 := by
  have h := key_id w ζ
  have h1 : 0 < ‖1 - starRingEnd ℂ w * ζ‖ := norm_pos_iff.2 hd
  have h2 : 0 < 1 - ‖ζ‖ ^ 2 := by nlinarith [norm_nonneg ζ]
  rw [norm_div, div_lt_one h1, ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), ← sub_pos, h, mul_pos_iff_of_pos_right h2,
    sub_pos, sq_lt_one_iff₀ (norm_nonneg _)]

lemma rot_bij (c : Circle) {z : ℂ} (hz : z ∈ D) : BijOn (fun w => G (fun t => c * t) z w) D D := by
  have hz' : ‖z‖ < 1 := by simpa using hz
  set ζ : ℂ := c * z with hζd
  have hζ : ‖ζ‖ < 1 := (cz c z).trans_lt hz'
  have hform : ∀ w ∈ D, G (fun t => c * t) z w = (ζ - w) / (1 - starRingEnd ℂ w * ζ) := fun w hw => rot_formula c hz hw
  refine ⟨fun w hw => ?_, fun w hw w' hw' heq => ?_, fun v hv => ?_⟩
  · have hw1 : ‖w‖ < 1 := by simpa using hw
    have := (φ_lt_iff hζ (den_ne hw1 hζ.le)).2 hw1
    simp only [hform w hw]; simpa using this
  · simp only [hform w hw, hform w' hw'] at heq
    have hw1 : ‖w‖ < 1 := by simpa using hw
    have hw2 : ‖w'‖ < 1 := by simpa using hw'
    have hd := den_ne hw1 hζ.le
    have hd' := den_ne hw2 hζ.le
    have hv := (φ_lt_iff hζ hd).2 hw1
    set v := (ζ - w) / (1 - starRingEnd ℂ w * ζ) with hvd
    have e1 : ζ - w = v * (1 - starRingEnd ℂ w * ζ) := by rw [hvd, div_mul_cancel₀ _ hd]
    have e2 : ζ - w' = v * (1 - starRingEnd ℂ w' * ζ) := by rw [heq, div_mul_cancel₀ _ hd']
    have e3 : w - w' = v * ζ * starRingEnd ℂ (w - w') := by rw [map_sub]; linear_combination e2 - e1
    have e4 := congrArg norm e3
    rw [norm_mul, norm_mul, RCLike.norm_conj] at e4
    have h5 : ‖v‖ * ‖ζ‖ < 1 := by nlinarith [norm_nonneg v, norm_nonneg ζ]
    have h6 : ‖w - w'‖ = 0 := by nlinarith [norm_nonneg (w - w')]
    exact sub_eq_zero.1 (norm_eq_zero.1 h6)
  · have hv1 : ‖v‖ < 1 := by simpa using hv
    set a := v * ζ with had
    have ha : ‖a‖ < 1 := by rw [had, norm_mul]; nlinarith [norm_nonneg v, norm_nonneg ζ]
    have hq : (1 - ((‖a‖ ^ 2 : ℝ) : ℂ)) ≠ 0 := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub]
      have : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
      exact_mod_cast this.ne'
    let w := ((ζ - v) + a * starRingEnd ℂ (ζ - v)) / (1 - ((‖a‖ ^ 2 : ℝ) : ℂ))
    have hwc : starRingEnd ℂ w = (starRingEnd ℂ (ζ - v) + starRingEnd ℂ a * (ζ - v)) / (1 - ((‖a‖ ^ 2 : ℝ) : ℂ)) := by
      simp only [w, map_div₀, map_add, map_mul, Complex.conj_conj, map_one, Complex.conj_ofReal, map_sub]
    have hn := conj_mul_norm a
    have e : w - a * starRingEnd ℂ w = ζ - v := by
      rw [hwc]
      simp only [w]
      field_simp
      linear_combination (-(ζ - v)) * hn
    have e1 : ζ - w = v * (1 - starRingEnd ℂ w * ζ) := by rw [had] at e; linear_combination -e
    have hd : 1 - starRingEnd ℂ w * ζ ≠ 0 := by
      intro h0
      rw [h0, mul_zero, sub_eq_zero] at e1
      rw [← e1, conj_mul_norm] at h0
      have : (1 : ℝ) - ‖ζ‖ ^ 2 = 0 := by exact_mod_cast h0
      nlinarith [norm_nonneg ζ]
    have e2 : (ζ - w) / (1 - starRingEnd ℂ w * ζ) = v := by rw [div_eq_iff hd]; exact e1
    have hw1 : ‖w‖ < 1 := (φ_lt_iff hζ hd).1 (by rw [e2]; exact hv1)
    have hwD : w ∈ D := by simpa using hw1
    exact ⟨w, hwD, by simp only [hform w hwD]; exact e2⟩

lemma rot_dw (c : Circle) {z w : ℂ} (hz : z ∈ D) (hw : w ∈ D) :
    ∃ A B : ℂ, A ≠ 0 ∧ ‖B‖ ≤ ‖z‖ * ‖A‖ ∧
      HasFDerivAt (fun w => G (fun t => c * t) z w)
        (A • ContinuousLinearMap.id ℝ ℂ + B • (Complex.conjCLE : ℂ →L[ℝ] ℂ)) w := by
  have hz' : ‖z‖ < 1 := by simpa using hz
  have hw1 : ‖w‖ < 1 := by simpa using hw
  set ζ : ℂ := c * z with hζd
  have hζe : ‖ζ‖ = ‖z‖ := cz c z
  have hζ : ‖ζ‖ < 1 := hζe ▸ hz'
  have hd := den_ne hw1 hζ.le
  have hd0 : 0 < ‖1 - starRingEnd ℂ w * ζ‖ := norm_pos_iff.2 hd
  have hv := (φ_lt_iff hζ hd).2 hw1
  refine ⟨-(1 - starRingEnd ℂ w * ζ)⁻¹, (ζ - w) / (1 - starRingEnd ℂ w * ζ) * ζ * (1 - starRingEnd ℂ w * ζ)⁻¹,
    neg_ne_zero.2 (inv_ne_zero hd), ?_, ?_⟩
  · rw [norm_mul, norm_mul, norm_neg, hζe]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    exact mul_le_of_le_one_left (norm_nonneg _) hv.le
  · have h1 : HasFDerivAt (fun w : ℂ => ζ - w) (-(ContinuousLinearMap.id ℝ ℂ)) w := (hasFDerivAt_id w).const_sub ζ
    have h2 : HasFDerivAt (fun w : ℂ => 1 - starRingEnd ℂ w * ζ) (-(ζ • (Complex.conjCLE : ℂ →L[ℝ] ℂ))) w := by
      have h3 : HasFDerivAt (fun w : ℂ => starRingEnd ℂ w) (Complex.conjCLE : ℂ →L[ℝ] ℂ) w :=
        (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt
      exact (h3.mul_const ζ).const_sub 1
    have h6 : HasFDerivAt (fun w : ℂ => (1 - starRingEnd ℂ w * ζ)⁻¹) _ w :=
      ((hasDerivAt_inv hd).hasFDerivAt.restrictScalars ℝ).comp w h2
    have h4 := h1.mul h6
    have h5 : (fun w => G (fun t => c * t) z w) =ᶠ[𝓝 w] fun w => (ζ - w) * (1 - starRingEnd ℂ w * ζ)⁻¹ := by
      filter_upwards [isOpen_ball.mem_nhds hw] with y hy
      rw [rot_formula c hz hy, div_eq_mul_inv]
    refine HasFDerivAt.congr_of_eventuallyEq (h4.congr_fderiv ?_) h5
    ext1 x
    simp
    field_simp
    ring

end MO71455

open OMA.S_mo_71455_c2 MO71455 Set Metric in
theorem OMA.solution : type_of% @OMA.S_mo_71455_c2.main := by
  refine ⟨fun h => ⟨not_uc h, not_ext h, ?_⟩, fun c => ⟨fun z hz w hw => rot_formula c hz hw, fun z hz w hw =>
    ⟨(rot_deriv c hz hw).differentiableAt, lower c hz hw⟩, fun z hz ε hε => upper c hz hε,
    fun z hz => ⟨rot_bij c hz, fun w hw => rot_dw c hz hw⟩⟩⟩
  rintro k hk ⟨hf, M, hM⟩
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  exact not_uc h (lip_of_bdd (isOpen_ball.prod isOpen_ball) ((convex_ball _ _).prod (convex_ball _ _))
    (isBounded_ball.prod isBounded_ball) k hf M hM)
