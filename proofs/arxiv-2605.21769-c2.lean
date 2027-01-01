import OMAStatements.S_arxiv_2605_21769_c2
import Mathlib

namespace Kd0Euler

open Real

/-- The Cauchy–Euler family and its derivative. -/
lemma family_deriv (μ ω c₁ c₂ : ℝ) (hω : ω ^ 2 = μ ^ 2 - 1/4) (t : ℝ) (ht : -1 < t) :
    HasDerivAt (fun s => Real.sqrt (1 + s) *
        (c₁ * Real.cos (ω * Real.log (1 + s)) + c₂ * Real.sin (ω * Real.log (1 + s))))
      (((c₁ * Real.cos (ω * Real.log (1 + t)) + c₂ * Real.sin (ω * Real.log (1 + t))) / 2 +
        ω * (-c₁ * Real.sin (ω * Real.log (1 + t)) + c₂ * Real.cos (ω * Real.log (1 + t)))) /
          Real.sqrt (1 + t)) t ∧
    HasDerivAt (fun s =>
        ((c₁ * Real.cos (ω * Real.log (1 + s)) + c₂ * Real.sin (ω * Real.log (1 + s))) / 2 +
          ω * (-c₁ * Real.sin (ω * Real.log (1 + s)) + c₂ * Real.cos (ω * Real.log (1 + s)))) /
            Real.sqrt (1 + s))
      (-(μ ^ 2 / (1 + t) ^ 2) * (Real.sqrt (1 + t) *
        (c₁ * Real.cos (ω * Real.log (1 + t)) + c₂ * Real.sin (ω * Real.log (1 + t))))) t := by
  have hpos : 0 < 1 + t := by linarith
  have hs : HasDerivAt (fun s : ℝ => 1 + s) 1 t := (hasDerivAt_id t).const_add 1
  have hr : HasDerivAt (fun s : ℝ => Real.sqrt (1 + s)) (1 / (2 * Real.sqrt (1 + t))) t := by
    have := (Real.hasDerivAt_sqrt (ne_of_gt hpos)).comp t hs
    simpa [Function.comp_def] using this
  have hL : HasDerivAt (fun s : ℝ => ω * Real.log (1 + s)) (ω * (1 / (1 + t))) t := by
    have := ((Real.hasDerivAt_log (ne_of_gt hpos)).comp t hs).const_mul ω
    simpa using this
  have hc := (Real.hasDerivAt_cos _).comp t hL
  have hsn := (Real.hasDerivAt_sin _).comp t hL
  have hg := (hc.const_mul c₁).add (hsn.const_mul c₂)
  have hg' := ((hsn.const_mul (-c₁)).add (hc.const_mul c₂))
  have hr0 : 0 < Real.sqrt (1 + t) := Real.sqrt_pos.2 hpos
  have hr2 : Real.sqrt (1 + t) ^ 2 = 1 + t := Real.sq_sqrt hpos.le
  constructor
  · have H := hr.mul hg
    refine H.congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply]
    set r := Real.sqrt (1 + t)
    set θ := ω * Real.log (1 + t)
    rw [← hr2]
    field_simp
  · have H := ((hg.div_const 2).add (hg'.const_mul ω)).div hr (ne_of_gt hr0)
    refine H.congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply]
    set r := Real.sqrt (1 + t)
    set θ := ω * Real.log (1 + t)
    have hμ : μ ^ 2 = ω ^ 2 + 1/4 := by linarith
    rw [hμ, ← hr2]
    field_simp
    ring

end Kd0Euler

open Real Kd0Euler in
theorem OMA.solution : type_of% @OMA.S_arxiv_2605_21769_c2.main := by
  intro μ hμ
  set ω := Real.sqrt (μ ^ 2 - 1/4) with hωdef
  have hω2 : ω ^ 2 = μ ^ 2 - 1/4 := Real.sq_sqrt (by linarith)
  have hω0 : 0 < ω := Real.sqrt_pos.2 (by linarith)
  refine ⟨fun c₁ c₂ => ⟨_, fun t ht => family_deriv μ ω c₁ c₂ hω2 t ht⟩, ?_⟩
  intro h h' hh hh' T hT
  set b := (1 + T) * Real.exp (π / ω) - 1 with hb
  have hTb : T < b := by
    have : 1 < Real.exp (π / ω) := Real.one_lt_exp_iff.2 (div_pos Real.pi_pos hω0)
    nlinarith
  set θ₀ := ω * Real.log (1 + T) with hθ₀
  -- the comparison solution `√(1+t) sin(ω log(1+t) - θ₀)`
  set c₁ := -Real.sin θ₀
  set c₂ := Real.cos θ₀
  let u : ℝ → ℝ := fun s => Real.sqrt (1 + s) *
    (c₁ * Real.cos (ω * Real.log (1 + s)) + c₂ * Real.sin (ω * Real.log (1 + s)))
  let u₁ : ℝ → ℝ := fun s =>
    ((c₁ * Real.cos (ω * Real.log (1 + s)) + c₂ * Real.sin (ω * Real.log (1 + s))) / 2 +
      ω * (-c₁ * Real.sin (ω * Real.log (1 + s)) + c₂ * Real.cos (ω * Real.log (1 + s)))) /
        Real.sqrt (1 + s)
  have hu : ∀ t, -1 < t → HasDerivAt u (u₁ t) t := fun t ht =>
    (family_deriv μ ω c₁ c₂ hω2 t ht).1
  have hu₁ : ∀ t, -1 < t → HasDerivAt u₁ (-(μ ^ 2 / (1 + t) ^ 2) * u t) t := fun t ht =>
    (family_deriv μ ω c₁ c₂ hω2 t ht).2
  -- values at the ends of the shell
  have hlogT : ω * Real.log (1 + T) = θ₀ := rfl
  have hlogb : ω * Real.log (1 + b) = θ₀ + π := by
    have : 1 + b = (1 + T) * Real.exp (π / ω) := by rw [hb]; ring
    rw [this, Real.log_mul (by linarith) (Real.exp_pos _).ne', Real.log_exp]
    field_simp
    rw [hθ₀]
  have hsT : 0 < Real.sqrt (1 + T) := Real.sqrt_pos.2 (by linarith)
  have hsb : 0 < Real.sqrt (1 + b) := Real.sqrt_pos.2 (by linarith)
  have huT : u T = 0 := by
    simp only [u, hlogT, c₁, c₂]; ring
  have hub : u b = 0 := by
    simp only [u, hlogb, c₁, c₂, Real.cos_add_pi, Real.sin_add_pi]; ring
  have hu₁T : 0 < u₁ T := by
    simp only [u₁, hlogT, c₁, c₂]
    have : (-Real.sin θ₀ * Real.cos θ₀ + Real.cos θ₀ * Real.sin θ₀) / 2 +
        ω * (- -Real.sin θ₀ * Real.sin θ₀ + Real.cos θ₀ * Real.cos θ₀) = ω := by
      have := Real.sin_sq_add_cos_sq θ₀; nlinarith
    rw [this]; exact div_pos hω0 hsT
  have hu₁b : u₁ b < 0 := by
    simp only [u₁, hlogb, c₁, c₂, Real.cos_add_pi, Real.sin_add_pi]
    have : (-Real.sin θ₀ * -Real.cos θ₀ + Real.cos θ₀ * -Real.sin θ₀) / 2 +
        ω * (- -Real.sin θ₀ * -Real.sin θ₀ + Real.cos θ₀ * -Real.cos θ₀) = -ω := by
      have := Real.sin_sq_add_cos_sq θ₀; nlinarith
    rw [this]; exact div_neg_of_neg_of_pos (by linarith) hsb
  -- the Wronskian is constant on the shell
  let W : ℝ → ℝ := fun s => h s * u₁ s - h' s * u s
  have hW : ∀ t, 0 < t → HasDerivAt W 0 t := by
    intro t ht
    have H := ((hh t ht).mul (hu₁ t (by linarith))).sub ((hh' t ht).mul (hu t (by linarith)))
    refine H.congr_deriv ?_
    ring
  have hWc : ∀ x ∈ Set.Icc T b, W x = W T := by
    apply constant_of_has_deriv_right_zero
    · intro x hx
      exact (hW x (by linarith [hx.1])).continuousAt.continuousWithinAt
    · intro x hx
      exact (hW x (by linarith [hx.1])).hasDerivWithinAt
  have hWeq : h T * u₁ T = h b * u₁ b := by
    have := hWc b ⟨hTb.le, le_rfl⟩
    simp only [W, huT, hub, mul_zero, sub_zero] at this
    linarith
  have hcont : ContinuousOn h (Set.Icc T b) := fun x hx =>
    (hh x (by linarith [hx.1])).continuousAt.continuousWithinAt
  rcases lt_trichotomy (h T) 0 with hneg | hzero | hpos
  · have hbpos : 0 < h b := by
      by_contra hc; push Not at hc
      have : h T * u₁ T < 0 := mul_neg_of_neg_of_pos hneg hu₁T
      have : 0 ≤ h b * u₁ b := mul_nonneg_of_nonpos_of_nonpos hc hu₁b.le
      linarith
    obtain ⟨t, ht, h0⟩ := intermediate_value_Icc hTb.le hcont ⟨hneg.le, hbpos.le⟩
    exact ⟨t, ht, h0⟩
  · exact ⟨T, ⟨le_rfl, hTb.le⟩, hzero⟩
  · have hbneg : h b < 0 := by
      by_contra hc; push Not at hc
      have : 0 < h T * u₁ T := mul_pos hpos hu₁T
      have : h b * u₁ b ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc hu₁b.le
      linarith
    obtain ⟨t, ht, h0⟩ := intermediate_value_Icc' hTb.le hcont ⟨hbneg.le, hpos.le⟩
    exact ⟨t, ht, h0⟩
