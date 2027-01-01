import OMAStatements.S_mo_295591_c2
import Mathlib

namespace W2_295591

open MeasureTheory Set

lemma hasDeriv_weighted (Y g : ℝ → ℝ) (k t : ℝ) (hY : HasDerivAt Y (g t) t) :
    HasDerivAt (fun s => Real.exp (k * s) * Y s) (Real.exp (k * t) * (k * Y t + g t)) t := by
  have h1 : HasDerivAt (fun s => k * s) k t := by
    simpa using (hasDerivAt_id t).const_mul k
  have h2 := h1.exp
  have h3 := h2.mul hY
  exact h3.congr_deriv (by ring)

lemma contOn_weighted (Y g : ℝ → ℝ) (k : ℝ) (hY : ∀ t, 0 ≤ t → HasDerivAt Y (g t) t) :
    ContinuousOn (fun s => Real.exp (k * s) * Y s) (Ici 0) := fun t ht =>
  (hasDeriv_weighted Y g k t (hY t ht)).continuousAt.continuousWithinAt

lemma derivWithin_weighted (Y g : ℝ → ℝ) (k : ℝ) (hY : ∀ t, 0 ≤ t → HasDerivAt Y (g t) t) :
    ∀ x ∈ interior (Ici (0 : ℝ)), HasDerivWithinAt (fun s => Real.exp (k * s) * Y s)
      (Real.exp (k * x) * (k * Y x + g x)) (interior (Ici 0)) x := by
  intro x hx
  rw [interior_Ici] at hx
  exact (hasDeriv_weighted Y g k x (hY x (le_of_lt hx))).hasDerivWithinAt

lemma exp_split (k t y : ℝ) : y = Real.exp (-k * t) * (Real.exp (k * t) * y) := by
  rw [← mul_assoc, ← Real.exp_add]
  have : -k * t + k * t = 0 := by ring
  rw [this, Real.exp_zero, one_mul]

lemma lintegral_exp (y₀ k : ℝ) (hk : 0 < k) (hy : 0 ≤ y₀) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (y₀ * Real.exp (-k * t)) = ENNReal.ofReal (y₀ / k) := by
  have hint : IntegrableOn (fun t : ℝ => y₀ * Real.exp (-k * t)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hk) 0).const_mul y₀
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun t => by positivity)]
  congr 1
  rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hk) 0]
  simp only [mul_zero, Real.exp_zero]
  field_simp

end W2_295591

open W2_295591 MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_mo_295591_c2.main := by
  intro Y g c C y₀ hc hcC hy hY0 hY hb
  have hC : 0 < C := lt_of_lt_of_le hc hcC
  have hanti : AntitoneOn (fun s => Real.exp (c * s) * Y s) (Ici 0) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) (contOn_weighted Y g c hY)
      (derivWithin_weighted Y g c hY) (by
        intro x hx
        rw [interior_Ici] at hx
        have := (hb x (le_of_lt hx)).2
        have he := Real.exp_pos (c * x)
        nlinarith)
  have hmono : MonotoneOn (fun s => Real.exp (C * s) * Y s) (Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) (contOn_weighted Y g C hY)
      (derivWithin_weighted Y g C hY) (by
        intro x hx
        rw [interior_Ici] at hx
        have := (hb x (le_of_lt hx)).1
        have he := Real.exp_pos (C * x)
        nlinarith)
  have hpt : ∀ t, 0 ≤ t → y₀ * Real.exp (-C * t) ≤ Y t ∧ Y t ≤ y₀ * Real.exp (-c * t) := by
    intro t ht
    have h0 : (0 : ℝ) ∈ Ici (0 : ℝ) := le_refl (0 : ℝ)
    have htm : t ∈ Ici (0 : ℝ) := ht
    have hu := hanti h0 htm ht
    have hl := hmono h0 htm ht
    simp only [mul_zero, Real.exp_zero, one_mul, hY0] at hu hl
    constructor
    · rw [exp_split C t (Y t), mul_comm y₀]
      exact mul_le_mul_of_nonneg_left hl (Real.exp_pos _).le
    · rw [exp_split c t (Y t), mul_comm y₀]
      exact mul_le_mul_of_nonneg_left hu (Real.exp_pos _).le
  refine ⟨hpt, ?_, ?_⟩
  · rw [← lintegral_exp y₀ C hC hy]
    apply lintegral_mono_ae
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun t ht => ?_)
    exact ENNReal.ofReal_le_ofReal (hpt t (le_of_lt ht)).1
  · rw [← lintegral_exp y₀ c hc hy]
    apply lintegral_mono_ae
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun t ht => ?_)
    exact ENNReal.ofReal_le_ofReal (hpt t (le_of_lt ht)).2
