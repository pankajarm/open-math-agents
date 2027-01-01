import OMAStatements.S_mo_77875_c2
import Mathlib

namespace MO77875Aux

open Real MeasureTheory Complex Set

lemma memLp_of_cont {f : ℝ → ℂ} (hf : Continuous f) (a b : ℝ) :
    MemLp f 2 (volume.restrict (Ioc a b)) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
    hf.continuousOn
  have htop : MemLp f ⊤ (volume.restrict (Ioc a b)) := by
    refine memLp_top_of_bound hf.aestronglyMeasurable C ?_
    rw [ae_restrict_iff' measurableSet_Ioc]
    exact Filter.Eventually.of_forall fun x hx => hC x (Ioc_subset_Icc_self hx)
  have : IsFiniteMeasure (volume.restrict (Ioc a b)) := by
    constructor; rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top
  exact htop.mono_exponent le_top

lemma two_pi_pos : (0 : ℝ) < 2 * π := by positivity

lemma coeff_le (u ξ : ℝ → ℂ) (hξ : Continuous ξ) (hu : ∀ x, HasDerivAt u (ξ x) x)
    (hper : u 0 = u (2 * π)) (hmean : ∫ x in (0 : ℝ)..2 * π, u x = 0) (n : ℤ) :
    ‖fourierCoeffOn two_pi_pos u n‖ ^ 2 ≤ ‖fourierCoeffOn two_pi_pos ξ n‖ ^ 2 := by
  by_cases hn : n = 0
  · subst hn
    have h0 : fourierCoeffOn two_pi_pos u 0 = 0 := by
      rw [fourierCoeffOn_eq_integral]
      simp only [neg_zero, fourier_zero, one_smul, hmean, smul_zero]
    rw [h0, norm_zero, zero_pow two_ne_zero]; positivity
  · have h := fourierCoeffOn_of_hasDerivAt two_pi_pos hn (fun x _ => hu x)
      (hξ.intervalIntegrable _ _)
    rw [← hper, sub_self, mul_zero, zero_sub] at h
    have hn' : (n : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hn
    have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr pi_ne_zero
    have h2 : fourierCoeffOn two_pi_pos u n * (I * n) = fourierCoeffOn two_pi_pos ξ n := by
      rw [h]; push_cast; field_simp; ring
    have h3 : ‖fourierCoeffOn two_pi_pos u n‖ * |(n : ℝ)| = ‖fourierCoeffOn two_pi_pos ξ n‖ := by
      rw [← h2, norm_mul, norm_mul, norm_I, one_mul, norm_intCast]
    have h4 : (1 : ℝ) ≤ |(n : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hn
    have h5 : ‖fourierCoeffOn two_pi_pos u n‖ ≤ ‖fourierCoeffOn two_pi_pos ξ n‖ := by
      rw [← h3]; nlinarith [norm_nonneg (fourierCoeffOn two_pi_pos u n)]
    exact pow_le_pow_left₀ (norm_nonneg _) h5 2

end MO77875Aux

open Real MeasureTheory Complex Set in
theorem OMA.solution : type_of% @OMA.S_mo_77875_c2.main := by
  refine ⟨fun u ξ hξ hu hper hmean => ?_, ?_⟩
  · have hucont : Continuous u := continuous_iff_continuousAt.mpr fun x => (hu x).continuousAt
    have H1 := hasSum_sq_fourierCoeffOn MO77875Aux.two_pi_pos (MO77875Aux.memLp_of_cont hucont 0 (2 * π))
    have H2 := hasSum_sq_fourierCoeffOn MO77875Aux.two_pi_pos (MO77875Aux.memLp_of_cont hξ 0 (2 * π))
    have hle := hasSum_le (MO77875Aux.coeff_le u ξ hξ hu hper hmean) H1 H2
    rw [sub_zero, smul_eq_mul, smul_eq_mul] at hle
    have hp : 0 < (2 * π)⁻¹ := inv_pos.mpr MO77875Aux.two_pi_pos
    exact le_of_mul_le_mul_left hle hp
  · refine ⟨fun x => exp (x * I), fun x => I * exp (x * I), by fun_prop, fun x => ?_, ?_, ?_, ?_, ?_⟩
    · have := ((hasDerivAt_id (x : ℂ)).mul_const I).cexp
      have h2 := this.comp_ofReal
      simp only [id, one_mul] at h2
      convert h2 using 1; ring
    · simp only [ofReal_zero, zero_mul, Complex.exp_zero]
      rw [show ((2 * π : ℝ) : ℂ) * I = 2 * π * I by push_cast; ring, exp_two_pi_mul_I]
    · show ∫ x in (0:ℝ)..2 * π, exp (x * I) = 0
      simp_rw [mul_comm _ I]
      rw [integral_exp_mul_complex (c := I) I_ne_zero]
      rw [show I * ((2 * π : ℝ) : ℂ) = 2 * π * I by push_cast; ring, exp_two_pi_mul_I]
      simp
    · simp only [norm_mul, norm_I, one_mul, norm_exp_ofReal_mul_I, one_pow]
      simp
    · simp only [norm_mul, norm_I, one_mul]
