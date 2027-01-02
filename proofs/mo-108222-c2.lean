import OMAStatements.S_mo_108222_c2
import Mathlib

namespace Sol108222
open OMA.S_mo_108222_c2 Filter Topology MeasureTheory Set

theorem anti {F F' : ℝ → ℝ} {a : ℝ} (h : ∀ r > a, HasDerivAt F (F' r) r) (h' : ∀ r > a, F' r ≤ 0) :
    AntitoneOn F (Ioi a) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ioi a) (fun r hr => (h r hr).continuousAt.continuousWithinAt) ?_ ?_
  · rw [interior_Ioi]; exact fun r hr => (h r hr).differentiableAt.differentiableWithinAt
  · rw [interior_Ioi]; intro r hr; rw [(h r hr).deriv]; exact h' r hr

theorem bounds {f f1 f2 : ℝ → ℝ} (d1 : ∀ r > 0, HasDerivAt f (f1 r) r) (d2 : ∀ r > 0, HasDerivAt f1 (f2 r) r)
    (hpos : ∀ r > 0, 0 < f r) (hK : ∀ r > 0, f2 r ≤ f r) :
    (∀ r > 0, 0 ≤ f1 r + f r) ∧ AntitoneOn (fun r => (f1 r - f r) * Real.exp r) (Ioi 0) ∧
      AntitoneOn (fun r => - (f r * Real.exp r)) (Ioi 0) := by
  have A : AntitoneOn (fun r => (f1 r + f r) * Real.exp (-r)) (Ioi 0) := by
    refine anti (F' := fun r => (f2 r - f r) * Real.exp (-r)) (fun r hr => ?_) (fun r hr => ?_)
    · have := ((d2 r hr).add (d1 r hr)).mul ((hasDerivAt_neg r).exp)
      refine this.congr_deriv ?_
      simp only [Pi.add_apply]; ring
    · exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hK r hr]) (Real.exp_pos _).le
  have B : ∀ r > 0, 0 ≤ f1 r + f r := by
    intro t ht
    by_contra hneg
    have hneg := not_le.1 hneg
    set δ := -((f1 t + f t) * Real.exp (-t)) with hδ
    have hδ0 : 0 < δ := by
      have := mul_neg_of_neg_of_pos hneg (Real.exp_pos (-t))
      linarith
    have hb : ∀ r > t, f1 r + f r ≤ -δ * Real.exp r := by
      intro r hr
      have h := A (mem_Ioi.2 ht) (mem_Ioi.2 (ht.trans hr)) hr.le
      have h : (f1 r + f r) * Real.exp (-r) ≤ -δ := by rw [hδ, neg_neg]; exact h
      have h2 := mul_le_mul_of_nonneg_right h (Real.exp_pos r).le
      rwa [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at h2
    have C : AntitoneOn (fun r => f r * Real.exp r + δ * r) (Ioi t) := by
      refine anti (F' := fun r => (f1 r + f r) * Real.exp r + δ) (fun r hr => ?_) (fun r hr => ?_)
      · have := ((d1 r (ht.trans hr)).mul (Real.hasDerivAt_exp r)).add ((hasDerivAt_id r).const_mul δ)
        refine this.congr_deriv ?_
        ring
      · have h1 := mul_le_mul_of_nonneg_right (hb r hr) (Real.exp_pos r).le
        have h2 : 1 ≤ Real.exp r := Real.one_le_exp (ht.trans hr).le
        have h3 : 1 ≤ Real.exp r * Real.exp r := by nlinarith
        nlinarith
    set E := f (t + 1) * Real.exp (t + 1) + δ * (t + 1) with hE
    have hs : t + 1 ≤ max (t + 1) (E / δ) := le_max_left _ _
    have h := C (mem_Ioi.2 (by linarith)) (mem_Ioi.2 (by linarith)) hs
    have h1 : E ≤ δ * max (t + 1) (E / δ) := by
      have := mul_le_mul_of_nonneg_left (le_max_right (t + 1) (E / δ)) hδ0.le
      rwa [mul_div_cancel₀ _ hδ0.ne'] at this
    have h2 := mul_pos (hpos (max (t + 1) (E / δ)) (by linarith)) (Real.exp_pos (max (t + 1) (E / δ)))
    simp only at h
    linarith
  refine ⟨B, ?_, ?_⟩
  · refine anti (F' := fun r => (f2 r - f r) * Real.exp r) (fun r hr => ?_) (fun r hr => ?_)
    · have := ((d2 r hr).sub (d1 r hr)).mul (Real.hasDerivAt_exp r)
      refine this.congr_deriv ?_
      simp only [Pi.sub_apply]; ring
    · exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hK r hr]) (Real.exp_pos _).le
  · refine anti (F' := fun r => -((f1 r + f r) * Real.exp r)) (fun r hr => ?_) (fun r hr => ?_)
    · have := ((d1 r hr).mul (Real.hasDerivAt_exp r)).neg
      refine this.congr_deriv ?_
      ring
    · have := mul_nonneg (B r hr) (Real.exp_pos r).le
      linarith

end Sol108222

open Sol108222 OMA.S_mo_108222_c2 Filter Topology MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_108222_c2.main := by
  intro m V f hm hV hf hpos hK hvol
  have hf' := (contDiffOn_succ_iff_deriv_of_isOpen (n := 1) isOpen_Ioi).1 hf
  have d1 : ∀ r > 0, HasDerivAt f (deriv f r) r := fun r hr =>
    ((hf'.1 r hr).differentiableAt (Ioi_mem_nhds hr)).hasDerivAt
  have d2 : ∀ r > 0, HasDerivAt (deriv f) (deriv (deriv f) r) r := fun r hr =>
    (((hf'.2.2.differentiableOn one_ne_zero) r hr).differentiableAt (Ioi_mem_nhds hr)).hasDerivAt
  have hK' : ∀ r > 0, deriv (deriv f) r ≤ f r := by
    intro r hr
    have h := (abs_le.1 (hK r hr)).1
    rw [radialCurvature, le_div_iff₀ (hpos r hr)] at h
    linarith
  obtain ⟨b1, b2, b3⟩ := bounds d1 d2 hpos hK'
  have grow : ∀ r > 0, ∀ s ≥ r, f r * Real.exp r ≤ f s * Real.exp s := by
    intro r hr s hs
    have := b3 (mem_Ioi.2 hr) (mem_Ioi.2 (lt_of_lt_of_le hr hs)) hs
    simp only at this
    linarith
  constructor
  · -- the volume of the slices
    have hi : ∀ a b : ℝ, 0 ≤ a → a ≤ b → IntervalIntegrable (sliceVolume m V f) volume a b := by
      intro a b ha hab
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
      exact hvol.mono_set fun r hr => lt_of_le_of_lt ha hr.1
    have hlim := intervalIntegral_tendsto_integral_Ioi 0 hvol tendsto_id
    have hlim1 := intervalIntegral_tendsto_integral_Ioi 0 hvol (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_id)
    have htail : Tendsto (fun r : ℝ => Real.exp 1 ^ m * ∫ s in r..(r + 1), sliceVolume m V f s) atTop (𝓝 0) := by
      have h := (hlim1.sub hlim).const_mul (Real.exp 1 ^ m)
      rw [sub_self, mul_zero] at h
      refine h.congr' ?_
      filter_upwards [eventually_ge_atTop 0] with r hr
      simp only [id]
      rw [intervalIntegral.integral_interval_sub_left (hi 0 (r + 1) le_rfl (by linarith)) (hi 0 r le_rfl hr)]
    refine squeeze_zero' ?_ ?_ htail
    · filter_upwards [eventually_gt_atTop 0] with r hr
      exact mul_nonneg hV.le (pow_nonneg (hpos r hr).le _)
    · filter_upwards [eventually_gt_atTop 0] with r hr
      have hle : ∀ s ∈ Icc r (r + 1), sliceVolume m V f r ≤ Real.exp 1 ^ m * sliceVolume m V f s := by
        intro s hs
        have h1 := grow r hr s hs.1
        have hs0 : 0 < s := lt_of_lt_of_le hr hs.1
        have h2 : f r ≤ Real.exp 1 * f s := by
          have h3 : Real.exp s ≤ Real.exp 1 * Real.exp r := by
            rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith [hs.2])
          have h4 := h1.trans (mul_le_mul_of_nonneg_left h3 (hpos s hs0).le)
          have h5 : f r * Real.exp r ≤ (Real.exp 1 * f s) * Real.exp r := by linarith
          exact le_of_mul_le_mul_right h5 (Real.exp_pos r)
        have h6 := pow_le_pow_left₀ (hpos r hr).le h2 m
        rw [mul_pow] at h6
        have := mul_le_mul_of_nonneg_left h6 hV.le
        simp only [sliceVolume]
        linarith
      have hint := intervalIntegral.integral_mono_on (by linarith : r ≤ r + 1)
        (intervalIntegrable_const (c := sliceVolume m V f r)) ((hi r (r + 1) hr.le (by linarith)).const_mul _) hle
      simpa using hint
  · intro r hr
    have hr0 : 0 < r := by linarith
    have p1 := hpos 1 one_pos
    have pr := hpos r hr0
    rw [abs_le]
    constructor
    · have : -1 ≤ sliceCurvature f r := by
        rw [sliceCurvature, le_div_iff₀ pr]; linarith [b1 r hr0]
      linarith [le_max_left 1 (sliceCurvature f 1)]
    · set c := max 1 (sliceCurvature f 1) with hc
      have c1 : 1 ≤ c := le_max_left _ _
      have c2 : deriv f 1 ≤ c * f 1 := by
        have : sliceCurvature f 1 ≤ c := le_max_right _ _
        rwa [sliceCurvature, div_le_iff₀ p1] at this
      have h1 := b2 (mem_Ioi.2 one_pos) (mem_Ioi.2 hr0) hr
      have h2 := grow 1 one_pos r hr
      simp only at h1
      have e1 := Real.exp_pos 1
      have h3 : (deriv f 1 - f 1) * Real.exp 1 ≤ (c - 1) * (f 1 * Real.exp 1) := by nlinarith
      have h4 : (c - 1) * (f 1 * Real.exp 1) ≤ (c - 1) * (f r * Real.exp r) :=
        mul_le_mul_of_nonneg_left h2 (by linarith)
      rw [sliceCurvature, div_le_iff₀ pr]
      have h5 : (deriv f r - f r) * Real.exp r ≤ ((c - 1) * f r) * Real.exp r := by linarith
      have := le_of_mul_le_mul_right h5 (Real.exp_pos r)
      linarith
