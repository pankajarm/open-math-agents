import OMAStatements.S_mo_319845
import Mathlib.Probability.Moments.Variance
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic

open MeasureTheory OMA.S_mo_319845

theorem OMA.solution : type_of% @OMA.S_mo_319845.main := by
  intro B hB
  have hsB : 0 < Real.sinh (B / 2) := Real.sinh_pos_iff.mpr (by linarith)
  have hwB : 0 < width B := Real.arsinh_pos_iff.mpr (by positivity)
  set w₀ := width B / 2 with hw₀
  have hw₀pos : 0 < w₀ := by positivity
  set M := B * Real.cosh w₀ with hM
  have hMpos : 0 < M := mul_pos hB (Real.cosh_pos _)
  refine ⟨M / w₀, div_pos hMpos hw₀pos, ?_⟩
  intro C P _ μ _ pants l len area hpne hl harea hlen hcol
  obtain ⟨a, ha⟩ := hpne
  refine ⟨a, ha, ?_⟩
  obtain ⟨hla, hlB⟩ := hl a ha
  have hwl : w₀ < width (l a) := by
    have h1 : width B ≤ width (l a) := by
      unfold width
      rw [Real.arsinh_le_arsinh]
      have hsl : 0 < Real.sinh (l a / 2) := Real.sinh_pos_iff.mpr (by linarith)
      have : Real.sinh (l a / 2) ≤ Real.sinh (B / 2) := Real.sinh_le_sinh.mpr (by linarith)
      exact one_div_le_one_div_of_le hsl this
    linarith
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨p, rfl⟩
  obtain ⟨ρ, hρ1, hρ2, hρ3⟩ := hcol a ha w₀ hw₀pos hwl p
  have hpt : ∀ᵐ t ∂μ, (len p a) ^ 2 ≤ M * ∫ z, (ρ t z) ^ 2 * circ (l a) w₀ t ∂μ := by
    filter_upwards [hρ1] with t ht
    obtain ⟨h1, h2, h3⟩ := ht
    set c := circ (l a) w₀ t with hc
    have hcpos : 0 < c := mul_pos hla (Real.cosh_pos _)
    have hcM : c ≤ M := by
      have ht0 : 0 ≤ (t : ℝ) := t.2.1
      have ht1 : (t : ℝ) ≤ 1 := t.2.2
      have hcosh : Real.cosh (w₀ * t) ≤ Real.cosh w₀ := by
        rw [Real.cosh_le_cosh, abs_of_nonneg (by positivity), abs_of_nonneg hw₀pos.le]
        nlinarith
      exact mul_le_mul hlB hcosh (Real.cosh_pos _).le hB.le
    have hF2 : Integrable (fun z => (ρ t z * c) ^ 2) μ :=
      (h2.const_mul c).congr (Filter.Eventually.of_forall fun z => by ring)
    have hmem : MemLp (fun z => ρ t z * c) 2 μ :=
      (memLp_two_iff_integrable_sq h1.aestronglyMeasurable).mpr hF2
    have hv := ProbabilityTheory.variance_nonneg (fun z => ρ t z * c) μ
    rw [ProbabilityTheory.variance_eq_sub hmem] at hv
    simp only [Pi.pow_apply] at hv
    have hsq : ∫ z, (ρ t z * c) ^ 2 ∂μ = c * ∫ z, (ρ t z) ^ 2 * c ∂μ := by
      rw [← integral_const_mul]
      congr 1
      ext z
      ring
    have hnn : 0 ≤ ∫ z, (ρ t z) ^ 2 * c ∂μ :=
      integral_nonneg fun z => mul_nonneg (sq_nonneg _) hcpos.le
    have hlen0 := hlen p a
    have hsq2 : (len p a) ^ 2 ≤ (∫ z, ρ t z * c ∂μ) ^ 2 := pow_le_pow_left₀ hlen0 h3 2
    have hcm := mul_le_mul_of_nonneg_right hcM hnn
    nlinarith
  have hint : (len p a) ^ 2 ≤ M * ∫ t, ∫ z, (ρ t z) ^ 2 * circ (l a) w₀ t ∂μ ∂μ := by
    have := integral_mono_ae (integrable_const ((len p a) ^ 2)) (hρ2.const_mul M) hpt
    rw [integral_const_mul] at this
    simpa using this
  have hA := harea p
  show (len p a) ^ 2 / area p ≤ M / w₀
  rw [div_le_iff₀ hA]
  have h5 : M * ∫ t, ∫ z, (ρ t z) ^ 2 * circ (l a) w₀ t ∂μ ∂μ ≤ M / w₀ * area p := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hw₀pos]
    have := mul_le_mul_of_nonneg_left hρ3 hMpos.le
    linarith
  linarith
