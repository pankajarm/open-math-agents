import OMAStatements.S_mo_396645_c2
import Mathlib

/-! Proof: dominated convergence for the geometric and exponential series on [-R, R], and a pointwise bound off the real axis. -/

namespace W396645
open MeasureTheory OMA.S_mo_396645_c2

lemma upper (μ : Measure ℝ) [IsProbabilityMeasure μ] (z : ℂ) (hz : 0 < z.im) :
    ‖cauchyT μ z‖ ≤ 1 / z.im ∧ (cauchyT μ z).im < 0 := by
  have hne : ∀ x : ℝ, z - (x : ℂ) ≠ 0 := by
    intro x h
    have : (z - (x : ℂ)).im = 0 := by rw [h]; simp
    simp at this; linarith
  have hb : ∀ x : ℝ, ‖1 / (z - (x : ℂ))‖ ≤ 1 / z.im := by
    intro x
    have h1 : z.im ≤ ‖z - (x : ℂ)‖ := by simpa using Complex.im_le_norm (z - (x : ℂ))
    rw [norm_div, norm_one]
    exact one_div_le_one_div_of_le hz h1
  have hc : Continuous (fun x : ℝ => 1 / (z - (x : ℂ))) :=
    continuous_const.div (continuous_const.sub Complex.continuous_ofReal) hne
  have hint : Integrable (fun x : ℝ => 1 / (z - (x : ℂ))) μ :=
    Integrable.of_bound hc.aestronglyMeasurable (1 / z.im) (Filter.Eventually.of_forall hb)
  refine ⟨?_, ?_⟩
  · have := norm_integral_le_of_norm_le_const (μ := μ) (Filter.Eventually.of_forall hb)
    simpa [cauchyT] using this
  · have him : ∀ x : ℝ, (1 / (z - (x : ℂ))).im = -z.im / Complex.normSq (z - (x : ℂ)) := by
      intro x; rw [one_div, Complex.inv_im]; simp
    have hneg : ∀ x : ℝ, (1 / (z - (x : ℂ))).im < 0 := by
      intro x; rw [him]
      exact div_neg_of_neg_of_pos (by linarith) (Complex.normSq_pos.mpr (hne x))
    unfold cauchyT
    have h2 : (∫ x, 1 / (z - (x : ℂ)) ∂μ).im = ∫ x, (1 / (z - (x : ℂ))).im ∂μ := by
      have := integral_im hint
      simpa using this.symm
    rw [h2]
    have hpos : 0 < ∫ x, -(1 / (z - (x : ℂ))).im ∂μ := by
      rw [integral_pos_iff_support_of_nonneg_ae]
      · have : Function.support (fun x : ℝ => -(1 / (z - (x : ℂ))).im) = Set.univ := by
          ext x; simp only [Function.mem_support, Set.mem_univ, iff_true]
          have := hneg x; intro h; linarith
        rw [this]; simp
      · exact Filter.Eventually.of_forall (fun x => le_of_lt (neg_pos.mpr (hneg x)))
      · exact hint.im.neg
    rw [integral_neg] at hpos; linarith


lemma geomPt (z : ℂ) (x : ℝ) (h : ‖(x : ℂ)‖ < ‖z‖) :
    HasSum (fun n : ℕ => (x : ℂ) ^ n / z ^ (n + 1)) (1 / (z - (x : ℂ))) := by
  have hz : z ≠ 0 := by
    intro h0; rw [h0, norm_zero] at h; exact absurd h (not_lt.mpr (norm_nonneg _))
  have hr : ‖(x : ℂ) / z‖ < 1 := by
    rw [norm_div, div_lt_one (norm_pos_iff.mpr hz)]; exact h
  have hg := (hasSum_geometric_of_norm_lt_one hr).div_const z
  have hne : z - (x : ℂ) ≠ 0 := by
    intro h0; rw [sub_eq_zero] at h0; rw [h0] at h; exact lt_irrefl _ h
  have e1 : (fun n : ℕ => (x : ℂ) ^ n / z ^ (n + 1)) = fun i => ((x : ℂ) / z) ^ i / z := by
    funext n; rw [div_pow, pow_succ]; field_simp
  have e2 : 1 / (z - (x : ℂ)) = (1 - (x : ℂ) / z)⁻¹ / z := by field_simp
  rw [e1, e2]; exact hg

lemma cauchySeries (μ : Measure ℝ) [IsProbabilityMeasure μ] (R : ℝ) (hR : 0 ≤ R)
    (hsupp : ∀ᵐ x ∂μ, |x| ≤ R) (z : ℂ) (hz : R < ‖z‖) :
    HasSum (fun n : ℕ => (moment μ n : ℂ) / z ^ (n + 1)) (cauchyT μ z) := by
  have hzpos : 0 < ‖z‖ := lt_of_le_of_lt hR hz
  have key := hasSum_integral_of_dominated_convergence (μ := μ)
    (F := fun (n : ℕ) (x : ℝ) => (x : ℂ) ^ n / z ^ (n + 1))
    (f := fun x : ℝ => 1 / (z - (x : ℂ)))
    (fun n _ => R ^ n / ‖z‖ ^ (n + 1))
    (fun n => ((Complex.continuous_ofReal.pow n).div_const _).aestronglyMeasurable)
    (fun n => hsupp.mono (fun x hx => by
      rw [norm_div, norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      gcongr))
    (Filter.Eventually.of_forall (fun _ => by
      have : Summable (fun n : ℕ => (R / ‖z‖) ^ n / ‖z‖) :=
        (summable_geometric_of_lt_one (div_nonneg hR hzpos.le)
          ((div_lt_one hzpos).mpr hz)).div_const _
      convert this using 2 with n
      rw [div_pow, pow_succ]; field_simp))
    (integrable_const _)
    (hsupp.mono (fun x hx => geomPt z x (by
      rw [Complex.norm_real, Real.norm_eq_abs]; linarith)))
  have e : (fun n : ℕ => (moment μ n : ℂ) / z ^ (n + 1)) =
      fun n : ℕ => ∫ a : ℝ, (a : ℂ) ^ n / z ^ (n + 1) ∂μ := by
    funext n
    simp only [moment]
    rw [integral_div, ← integral_complex_ofReal]; push_cast; rfl
  rw [e]; exact key

lemma expSeries (μ : Measure ℝ) [IsProbabilityMeasure μ] (R : ℝ) (_hR : 0 ≤ R)
    (hsupp : ∀ᵐ x ∂μ, |x| ≤ R) (w : ℂ) :
    HasSum (fun n : ℕ => (moment μ n : ℂ) * w ^ n / (n.factorial : ℂ))
      (∫ x, Complex.exp (w * (x : ℂ)) ∂μ) := by
  have key := hasSum_integral_of_dominated_convergence (μ := μ)
    (F := fun (n : ℕ) (x : ℝ) => (w * (x : ℂ)) ^ n / (n.factorial : ℂ))
    (f := fun x : ℝ => Complex.exp (w * (x : ℂ)))
    (fun n _ => (‖w‖ * R) ^ n / (n.factorial : ℝ))
    (fun n => (((continuous_const.mul Complex.continuous_ofReal).pow n).div_const _).aestronglyMeasurable)
    (fun n => hsupp.mono (fun x hx => by
      rw [norm_div, norm_pow, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast]
      gcongr))
    (Filter.Eventually.of_forall (fun _ => Real.summable_pow_div_factorial _))
    (integrable_const _)
    (Filter.Eventually.of_forall (fun x => by
      have := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℂ) (w * (x : ℂ))
      rw [← Complex.exp_eq_exp_ℂ] at this
      exact this))
  have e : (fun n : ℕ => (moment μ n : ℂ) * w ^ n / (n.factorial : ℂ)) =
      fun n : ℕ => ∫ a : ℝ, (w * (a : ℂ)) ^ n / (n.factorial : ℂ) ∂μ := by
    funext n
    simp only [moment, mul_pow]
    rw [integral_div, integral_const_mul, ← integral_complex_ofReal]; push_cast; ring
  rw [e]; exact key

theorem mainP : ∀ (μ : Measure ℝ), IsProbabilityMeasure μ →
      (∀ z : ℂ, 0 < z.im → ‖cauchyT μ z‖ ≤ 1 / z.im ∧ (cauchyT μ z).im < 0) ∧
      ∀ R : ℝ, 0 ≤ R → (∀ᵐ x ∂μ, |x| ≤ R) →
        (∀ w : ℂ, HasSum (fun n : ℕ => (moment μ n : ℂ) * w ^ n / (n.factorial : ℂ))
            (∫ x, Complex.exp (w * (x : ℂ)) ∂μ)) ∧
        ∀ z : ℂ, R < ‖z‖ →
          HasSum (fun n : ℕ => (moment μ n : ℂ) / z ^ (n + 1)) (cauchyT μ z) := by
  intro μ hμ
  exact ⟨fun z hz => upper μ z hz, fun R hR hs =>
    ⟨fun w => expSeries μ R hR hs w, fun z hz => cauchySeries μ R hR hs z hz⟩⟩

end W396645

theorem OMA.solution : type_of% @OMA.S_mo_396645_c2.main := W396645.mainP
