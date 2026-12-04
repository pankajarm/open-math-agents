import OMAStatements.S_arxiv_2303_02564
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2303_02564.main := by
  intro β α hβ hα
  obtain ⟨hα0, hα1⟩ := hα
  refine ⟨15 / (2 * β * α), by positivity, ?_⟩
  intro N ε hN _ hε hεN _ _
  have hNpos : (0 : ℝ) < N := by
    have : (4 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hN4 : (4 : ℝ) ≤ N := by exact_mod_cast hN
  have hNe : N * ε ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hεN hNpos.le
    rwa [mul_inv_cancel₀ hNpos.ne'] at this
  have hε1 : ε < 1 := by
    have : (N : ℝ)⁻¹ ≤ 1 / 4 := by
      rw [inv_le_comm₀ hNpos (by norm_num)]; linarith
    linarith
  set D := ε + 2 * (1 - ε) / N with hD
  have hDpos : 0 < D := by
    have : 0 < 2 * (1 - ε) / N := by apply div_pos <;> linarith
    linarith
  have hdiff : OMA.S_arxiv_2303_02564.xLayer ε β (1 / 2) -
      OMA.S_arxiv_2303_02564.xLayer ε β (1 / 2 - (N : ℝ)⁻¹) =
      OMA.S_arxiv_2303_02564.grading * ε / β * Real.log (D / ε) := by
    unfold OMA.S_arxiv_2303_02564.xLayer
    have e1 : 1 - 2 * (1 - ε) * (1 / 2) = ε := by ring
    have e2 : 1 - 2 * (1 - ε) * (1 / 2 - (N : ℝ)⁻¹) = D := by
      rw [hD]; field_simp; ring
    rw [e1, e2, Real.log_div hDpos.ne' hε.ne']
    ring
  rw [hdiff]
  have hDle : D / ε ≤ 3 / (N * ε) := by
    rw [div_le_div_iff₀ hε (by positivity)]
    have : D ≤ 3 / N := by
      rw [hD]
      have h1 : 2 * (1 - ε) / N ≤ 2 / N := by
        apply div_le_div_of_nonneg_right _ hNpos.le; linarith
      have h2 : ε ≤ 1 / N := by rw [one_div]; exact hεN
      have : 3 / (N : ℝ) = 1 / N + 2 / N := by ring
      linarith
    calc D * (N * ε) ≤ 3 / N * (N * ε) := mul_le_mul_of_nonneg_right this (by positivity)
      _ = 3 * ε := by field_simp
  have hlog : Real.log (D / ε) ≤ (3 / (N * ε)) ^ α / α :=
    (Real.log_le_log (by positivity) hDle).trans (Real.log_le_rpow_div (by positivity) hα0)
  have hpow : (3 / (N * ε)) ^ α = 3 ^ α / ((N : ℝ) ^ α * ε ^ α) := by
    rw [Real.div_rpow (by norm_num) (by positivity), Real.mul_rpow hNpos.le hε.le]
  have h3 : (3 : ℝ) ^ α ≤ 3 := by
    calc (3 : ℝ) ^ α ≤ 3 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hα1
      _ = 3 := Real.rpow_one 3
  have hεa : 0 < ε ^ α := Real.rpow_pos_of_pos hε α
  have hNa : 0 < (N : ℝ) ^ α := Real.rpow_pos_of_pos hNpos α
  rw [Real.rpow_sub hε, Real.rpow_one, Real.rpow_neg hNpos.le]
  unfold OMA.S_arxiv_2303_02564.grading
  have hcoef : 0 ≤ 5 / 2 * ε / β := by positivity
  calc 5 / 2 * ε / β * Real.log (D / ε) ≤ 5 / 2 * ε / β * ((3 / (N * ε)) ^ α / α) :=
        mul_le_mul_of_nonneg_left hlog hcoef
    _ = 5 / 2 * ε / β * (3 ^ α / ((N : ℝ) ^ α * ε ^ α) / α) := by rw [hpow]
    _ ≤ 5 / 2 * ε / β * (3 / ((N : ℝ) ^ α * ε ^ α) / α) := by
        apply mul_le_mul_of_nonneg_left _ hcoef
        apply div_le_div_of_nonneg_right _ hα0.le
        exact div_le_div_of_nonneg_right h3 (by positivity)
    _ = 15 / (2 * β * α) * (ε / ε ^ α) * ((N : ℝ) ^ α)⁻¹ := by
        field_simp; norm_num
