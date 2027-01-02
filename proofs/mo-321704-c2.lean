import OMAStatements.S_mo_321704_c2
import Mathlib

namespace HeunConn
open OMA.S_mo_321704_c2 Filter Topology MeasureTheory Set

lemma beta_real {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (fun x : ℝ => x ^ (a - 1) * (1 - x) ^ (b - 1)) volume 0 1 ∧
    ∫ x in (0 : ℝ)..1, x ^ (a - 1) * (1 - x) ^ (b - 1) = Real.Gamma a * Real.Gamma b / Real.Gamma (a + b) := by
  have hc : ∀ x ∈ Icc (0:ℝ) 1, (x : ℂ) ^ ((a : ℂ) - 1) * (1 - (x : ℂ)) ^ ((b : ℂ) - 1) =
      ((x ^ (a - 1) * (1 - x) ^ (b - 1) : ℝ) : ℂ) := by
    intro x hx
    push_cast
    rw [Complex.ofReal_cpow hx.1, Complex.ofReal_cpow (by linarith [hx.2])]
    push_cast; rfl
  have hi := Complex.betaIntegral_convergent (u := a) (v := b) (by simpa) (by simpa)
  constructor
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at hi ⊢
    have := hi.re
    refine this.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have e := hc x ⟨hx.1.le, hx.2⟩
    rw [e]; simp
  · have h1 := ProbabilityTheory.beta_eq_betaIntegralReal a b ha hb
    unfold ProbabilityTheory.beta at h1
    rw [h1, Complex.betaIntegral]
    rw [intervalIntegral.integral_congr (g := fun x : ℝ => ((x ^ (a - 1) * (1 - x) ^ (b - 1) : ℝ) : ℂ))]
    · rw [intervalIntegral.integral_ofReal]; simp
    · intro x hx
      rw [uIcc_of_le zero_le_one] at hx
      exact hc x hx

variable {p γ δ : ℝ}

lemma pow_int (hγ : γ < 1) (hδ : δ < 1) :
    IntervalIntegrable (fun x : ℝ => x ^ (-γ) * (1 - x) ^ (-δ)) volume 0 1 := by
  have := (beta_real (a := 1 - γ) (b := 1 - δ) (by linarith) (by linarith)).1
  simpa [show (1 - γ - 1) = -γ by ring, show (1 - δ - 1) = -δ by ring] using this

lemma w_int (hγ : γ < 1) (hδ : δ < 1) : IntervalIntegrable (w p γ δ) volume 0 1 :=
  (pow_int hγ hδ).continuousOn_mul (by fun_prop)

lemma w_deriv {z : ℝ} (hz : z ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (w p γ δ) (-(cheCoeff p γ δ z) * w p γ δ z) z := by
  have h0 : z ≠ 0 := hz.1.ne'
  have h1 : 1 - z ≠ 0 := by have := hz.2; intro h; linarith
  have h1' : z - 1 ≠ 0 := by intro h; apply h1; linarith
  have e1 : HasDerivAt (fun t : ℝ => Real.exp (-4 * p * t)) (Real.exp (-4 * p * z) * (-4 * p)) z := by
    have := ((hasDerivAt_id z).const_mul (-4 * p)).exp
    simpa using this
  have e2 : HasDerivAt (fun t : ℝ => t ^ (-γ)) (-γ * z ^ (-γ - 1)) z :=
    Real.hasDerivAt_rpow_const (Or.inl h0)
  have e3 : HasDerivAt (fun t : ℝ => (1 - t) ^ (-δ)) (-1 * -δ * (1 - z) ^ (-δ - 1)) z :=
    HasDerivAt.rpow_const (by simpa using (hasDerivAt_id z).const_sub 1) (Or.inl h1)
  have := e1.mul (e2.mul e3)
  refine this.congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [Real.rpow_sub_one h0, Real.rpow_sub_one h1]
  unfold cheCoeff w
  have : δ / (z - 1) = - (δ / (1 - z)) := by rw [← div_neg]; congr 1; ring
  rw [this]
  field_simp
  ring

lemma int_left (hγ : γ < 1) (hδ : δ < 1) {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1) :
    IntervalIntegrable (w p γ δ) volume 0 z :=
  (w_int hγ hδ).mono_set (by rw [uIcc_of_le hz.1, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_right hz.2)

lemma int_right (hγ : γ < 1) (hδ : δ < 1) {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1) :
    IntervalIntegrable (w p γ δ) volume z 1 :=
  (w_int hγ hδ).mono_set (by rw [uIcc_of_le hz.2, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_left hz.1)

lemma smeas {z : ℝ} (hz : z ∈ Ioo (0:ℝ) 1) : StronglyMeasurableAtFilter (w p γ δ) (𝓝 z) volume :=
  ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo
    (fun x hx => (w_deriv hx).continuousAt.continuousWithinAt) z hz

lemma d0 (hγ : γ < 1) (hδ : δ < 1) {z : ℝ} (hz : z ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (y0 p γ δ) ((1 - γ) * w p γ δ z) z :=
  (intervalIntegral.integral_hasDerivAt_right (int_left hγ hδ (Ioo_subset_Icc_self hz)) (smeas hz)
    (w_deriv hz).continuousAt).const_mul _

lemma d1 (hγ : γ < 1) (hδ : δ < 1) {z : ℝ} (hz : z ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (y1 p γ δ) ((1 - δ) * Real.exp (4 * p) * -w p γ δ z) z :=
  (intervalIntegral.integral_hasDerivAt_left (int_right hγ hδ (Ioo_subset_Icc_self hz)) (smeas hz)
    (w_deriv hz).continuousAt).const_mul _

lemma sol_of {y : ℝ → ℝ} (c : ℝ) (h : ∀ z ∈ Ioo (0:ℝ) 1, HasDerivAt y (c * w p γ δ z) z) :
    IsSolution p γ δ 0 0 y := by
  intro z hz
  have e : deriv y =ᶠ[𝓝 z] fun t => c * w p γ δ t := by
    filter_upwards [isOpen_Ioo.mem_nhds hz] with t ht using (h t ht).deriv
  have h2 : HasDerivAt (deriv y) (c * (-(cheCoeff p γ δ z) * w p γ δ z)) z :=
    ((w_deriv hz).const_mul c).congr_of_eventuallyEq e
  refine ⟨(h z hz).differentiableAt, h2.differentiableAt, ?_⟩
  rw [h2.deriv, (h z hz).deriv]
  simp [cheQ]; ring

lemma split (hγ : γ < 1) (hδ : δ < 1) {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1) :
    (∫ t in (0:ℝ)..z, w p γ δ t) + ∫ t in z..1, w p γ δ t = ∫ t in (0:ℝ)..1, w p γ δ t :=
  intervalIntegral.integral_add_adjacent_intervals (int_left hγ hδ hz) (int_right hγ hδ hz)

lemma prim_cont (hγ : γ < 1) (hδ : δ < 1) :
    ContinuousOn (fun z => ∫ t in (0:ℝ)..z, w p γ δ t) (Icc 0 1) := by
  have := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := 0) (b := 1) (f := w p γ δ)
    ((intervalIntegrable_iff' (μ := volume)).mp (w_int hγ hδ))
  rwa [uIcc_of_le zero_le_one] at this

lemma lim0 (hγ : γ < 1) (hδ : δ < 1) :
    Tendsto (fun z => y0 p γ δ z / z ^ (1 - γ)) (𝓝[>] 0) (𝓝 1) := by
  have hg : 0 < 1 - γ := by linarith
  have hI : ∀ᶠ z in 𝓝[>] (0:ℝ), z ∈ Ioo (0:ℝ) 1 := Ioo_mem_nhdsGT zero_lt_one
  refine HasDerivAt.lhopital_zero_nhdsGT (f' := fun z => (1 - γ) * w p γ δ z)
    (g' := fun z => (1 - γ) * z ^ (1 - γ - 1)) ?_ ?_ ?_ ?_ ?_ ?_
  · filter_upwards [hI] with z hz using d0 hγ hδ hz
  · filter_upwards [hI] with z hz using Real.hasDerivAt_rpow_const (Or.inl hz.1.ne')
  · filter_upwards [hI] with z hz
    have := Real.rpow_pos_of_pos hz.1 (1 - γ - 1)
    positivity
  · have h := (prim_cont (p := p) hγ hδ) 0 ⟨le_rfl, zero_le_one⟩
    have h2 : Tendsto (fun z => ∫ t in (0:ℝ)..z, w p γ δ t) (𝓝[>] 0) (𝓝 0) := by
      have := h.tendsto.mono_left (show 𝓝[>] (0:ℝ) ≤ 𝓝[Icc 0 1] 0 from
        nhdsWithin_le_iff.mpr (mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) Ioo_subset_Icc_self))
      simpa using this
    have h3 := h2.const_mul (1 - γ)
    rw [mul_zero] at h3
    exact h3
  · have : ContinuousAt (fun z : ℝ => z ^ (1 - γ)) 0 := Real.continuousAt_rpow_const _ _ (Or.inr hg.le)
    have := this.tendsto
    rw [Real.zero_rpow hg.ne'] at this
    exact this.mono_left nhdsWithin_le_nhds
  · have hc : ContinuousAt (fun z : ℝ => Real.exp (-4 * p * z) * (1 - z) ^ (-δ)) 0 := by
      refine ContinuousAt.mul (by fun_prop) ?_
      exact ContinuousAt.rpow_const (by fun_prop) (Or.inl (by norm_num))
    have := hc.tendsto
    simp only [mul_zero, Real.exp_zero, sub_zero, Real.one_rpow, mul_one] at this
    refine (this.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [hI] with z hz
    have h3 := Real.rpow_pos_of_pos hz.1 (-γ)
    rw [show 1 - γ - 1 = -γ by ring]
    unfold w; field_simp

lemma lim1 (hγ : γ < 1) (hδ : δ < 1) :
    Tendsto (fun z => y1 p γ δ z / (1 - z) ^ (1 - δ)) (𝓝[<] 1) (𝓝 1) := by
  have hg : 0 < 1 - δ := by linarith
  have hI : ∀ᶠ z in 𝓝[<] (1:ℝ), z ∈ Ioo (0:ℝ) 1 := Ioo_mem_nhdsLT zero_lt_one
  refine HasDerivAt.lhopital_zero_nhdsLT (f' := fun z => (1 - δ) * Real.exp (4 * p) * -w p γ δ z)
    (g' := fun z => -1 * (1 - δ) * (1 - z) ^ (1 - δ - 1)) ?_ ?_ ?_ ?_ ?_ ?_
  · filter_upwards [hI] with z hz using d1 hγ hδ hz
  · filter_upwards [hI] with z hz
    exact HasDerivAt.rpow_const (by simpa using (hasDerivAt_id z).const_sub 1)
      (Or.inl (by have := hz.2; intro h; linarith))
  · filter_upwards [hI] with z hz
    have := Real.rpow_pos_of_pos (show 0 < 1 - z by linarith [hz.2]) (1 - δ - 1)
    have : 0 < (1 - δ) * (1 - z) ^ (1 - δ - 1) := by positivity
    intro h; linarith
  · have h := (prim_cont (p := p) hγ hδ) 1 ⟨zero_le_one, le_rfl⟩
    have h2 : Tendsto (fun z => ∫ t in z..1, w p γ δ t) (𝓝[<] 1) (𝓝 0) := by
      have h3 := (h.tendsto.mono_left (show 𝓝[<] (1:ℝ) ≤ 𝓝[Icc 0 1] 1 from
        nhdsWithin_le_iff.mpr (mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) Ioo_subset_Icc_self))).const_sub
          (∫ t in (0:ℝ)..1, w p γ δ t)
      rw [sub_self] at h3
      refine h3.congr' ?_
      filter_upwards [hI] with z hz
      have := split (p := p) hγ hδ (Ioo_subset_Icc_self hz)
      linarith
    have h3 := h2.const_mul ((1 - δ) * Real.exp (4 * p))
    rw [mul_zero] at h3
    exact h3
  · have : ContinuousAt (fun z : ℝ => (1 - z) ^ (1 - δ)) 1 :=
      ContinuousAt.rpow_const (by fun_prop) (Or.inr hg.le)
    have := this.tendsto
    rw [sub_self, Real.zero_rpow hg.ne'] at this
    exact this.mono_left nhdsWithin_le_nhds
  · have hc : ContinuousAt (fun z : ℝ => Real.exp (4 * p) * Real.exp (-4 * p * z) * z ^ (-γ)) 1 := by
      refine ContinuousAt.mul (by fun_prop) ?_
      exact ContinuousAt.rpow_const (by fun_prop) (Or.inl (by norm_num))
    have := hc.tendsto
    rw [Real.one_rpow, mul_one, mul_one, ← Real.exp_add, show 4 * p + -4 * p = 0 by ring, Real.exp_zero] at this
    refine (this.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [hI] with z hz
    have h3 := Real.rpow_pos_of_pos (show 0 < 1 - z by linarith [hz.2]) (-δ)
    rw [show 1 - δ - 1 = -δ by ring]
    unfold w; field_simp

lemma series (hγ : γ < 1) (hδ : δ < 1) :
    HasSum (fun n : ℕ => (-4 * p) ^ n / (n.factorial : ℝ) *
      (Real.Gamma (n + 1 - γ) * Real.Gamma (1 - δ) / Real.Gamma (n + 2 - γ - δ)))
      (∫ t in (0:ℝ)..1, w p γ δ t) := by
  have hterm : ∀ n : ℕ, (-4 * p) ^ n / (n.factorial : ℝ) *
      (Real.Gamma (n + 1 - γ) * Real.Gamma (1 - δ) / Real.Gamma (n + 2 - γ - δ)) =
      ∫ t in (0:ℝ)..1, (-4 * p * t) ^ n / (n.factorial : ℝ) * (t ^ (-γ) * (1 - t) ^ (-δ)) := by
    intro n
    have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
    have hb := (beta_real (a := n + 1 - γ) (b := 1 - δ) (by linarith) (by linarith)).2
    rw [show (n:ℝ) + 2 - γ - δ = n + 1 - γ + (1 - δ) by ring, ← hb, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr_ae
    refine Eventually.of_forall fun t ht => ?_
    rw [uIoc_of_le zero_le_one] at ht
    rw [show (n:ℝ) + 1 - γ - 1 = -γ + n by ring, show 1 - δ - 1 = -δ by ring,
      Real.rpow_add_natCast ht.1.ne', mul_pow]
    ring
  simp_rw [hterm]
  have hw := pow_int hγ hδ
  have hnn : ∀ t ∈ Ioc (0:ℝ) 1, 0 ≤ t ^ (-γ) * (1 - t) ^ (-δ) := fun t ht =>
    mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.rpow_nonneg (by linarith [ht.2]) _)
  refine intervalIntegral.hasSum_integral_of_dominated_convergence
    (fun n t => |4 * p| ^ n / (n.factorial : ℝ) * (t ^ (-γ) * (1 - t) ^ (-δ))) ?_ ?_ ?_ ?_ ?_
  · intro n
    exact (by fun_prop : Measurable _).aestronglyMeasurable
  · intro n
    refine Eventually.of_forall fun t ht => ?_
    rw [uIoc_of_le zero_le_one] at ht
    rw [norm_mul, Real.norm_of_nonneg (hnn t ht), norm_div, norm_pow, Real.norm_natCast, Real.norm_eq_abs]
    have h1 : |-4 * p * t| ≤ |4 * p| := by
      rw [abs_mul, show -4 * p = -(4 * p) by ring, abs_neg, abs_of_pos ht.1]
      exact mul_le_of_le_one_right (abs_nonneg _) ht.2
    have := hnn t ht
    gcongr
  · exact Eventually.of_forall fun t _ => (Real.summable_pow_div_factorial _).mul_right _
  · simp_rw [tsum_mul_right]
    exact hw.const_mul _
  · refine Eventually.of_forall fun t _ => ?_
    unfold w
    refine HasSum.mul_right _ ?_
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp _

end HeunConn

open HeunConn in
theorem OMA.solution : type_of% @OMA.S_mo_321704_c2.main := by
  intro p γ δ hγ hδ
  refine ⟨?_, sol_of (1 - γ) fun z hz => d0 hγ hδ hz,
    sol_of (-((1 - δ) * Real.exp (4 * p))) fun z hz => (d1 hγ hδ hz).congr_deriv (by ring),
    lim0 hγ hδ, lim1 hγ hδ, _, series hγ hδ, ?_⟩
  · exact sol_of 0 fun z _ => by simpa using hasDerivAt_const z (1:ℝ)
  · intro z hz
    have h := split (p := p) hγ hδ (Set.Ioo_subset_Icc_self hz)
    have hd : 1 - δ ≠ 0 := by intro h; linarith
    have he : Real.exp (-4 * p) * Real.exp (4 * p) = 1 := by rw [← Real.exp_add]; simp
    unfold OMA.S_mo_321704_c2.y0 OMA.S_mo_321704_c2.y1
    rw [← h]
    have : -(Real.exp (-4 * p) * (1 - γ) / (1 - δ)) * ((1 - δ) * Real.exp (4 * p) *
        ∫ t in z..1, OMA.S_mo_321704_c2.w p γ δ t) = -((Real.exp (-4 * p) * Real.exp (4 * p)) * (1 - γ) *
        ∫ t in z..1, OMA.S_mo_321704_c2.w p γ δ t) := by field_simp
    rw [this, he]; ring
