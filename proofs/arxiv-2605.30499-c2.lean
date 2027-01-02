import OMAStatements.S_arxiv_2605_30499_c2
import Mathlib

namespace Kd0Ruin

open MeasureTheory Filter Topology OMA.S_arxiv_2605_30499_c2

lemma capital_eq (M Q : ℕ → ℝ) (hM : ∀ i, 0 < M i) (u : ℝ) (n : ℕ) :
    capital M Q u n = (u - fwdSum M Q n) / ∏ i ∈ Finset.range n, M (i + 1) := by
  induction n with
  | zero => simp [capital, fwdSum]
  | succ n ih =>
    have hP : 0 < ∏ i ∈ Finset.range n, M (i + 1) :=
      Finset.prod_pos (fun i _ => hM (i + 1))
    have hm : 0 < M (n + 1) := hM (n + 1)
    simp only [capital, ih, fwdSum, Finset.sum_range_succ, Finset.prod_range_succ]
    field_simp
    ring

lemma capital_nonpos_iff (M Q : ℕ → ℝ) (hM : ∀ i, 0 < M i) (u : ℝ) (n : ℕ) :
    capital M Q u n ≤ 0 ↔ u ≤ fwdSum M Q n := by
  have hP : 0 < ∏ i ∈ Finset.range n, M (i + 1) :=
    Finset.prod_pos (fun i _ => hM (i + 1))
  rw [capital_eq M Q hM, div_le_iff₀ hP, zero_mul, sub_nonpos]

lemma ratio_tendsto (β : ℝ) :
    Tendsto (fun u : ℝ => (u / (u - 1)) ^ β) atTop (𝓝 1) := by
  have h1 : Tendsto (fun u : ℝ => u - 1) atTop atTop := by
    simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_id
  have h2 : Tendsto (fun u : ℝ => 1 + (u - 1)⁻¹) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp h1)
  have h3 : Tendsto (fun u : ℝ => u / (u - 1)) atTop (𝓝 1) := by
    rw [add_zero] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with u hu
    have : u - 1 ≠ 0 := by linarith
    field_simp
    ring
  have := h3.rpow_const (p := β) (Or.inl one_ne_zero)
  simpa using this

end Kd0Ruin

open MeasureTheory Filter Topology OMA.S_arxiv_2605_30499_c2 Kd0Ruin in
theorem OMA.solution : type_of% @OMA.S_arxiv_2605_30499_c2.main := by
  intro Ω _ μ _ M Q hM β C
  have hMω : ∀ ω i, 0 < M i ω := fun ω i => hM i ω
  refine ⟨fun ω u n => capital_eq _ _ (hMω ω) u n,
    fun ω u n => capital_nonpos_iff _ _ (hMω ω) u n, ?_⟩
  intro hC
  set A : ℝ → Set Ω := fun u => {ω | ∃ n, u < fwdSum (fun i => M i ω) (fun i => Q i ω) n} with hA
  set R : ℝ → Set Ω := fun u =>
    {ω | ∃ n, capital (fun i => M i ω) (fun i => Q i ω) u n ≤ 0} with hR
  have hAR : ∀ u, A u ⊆ R u := by
    intro u ω ⟨n, hn⟩
    exact ⟨n, (capital_nonpos_iff _ _ (hMω ω) u n).2 hn.le⟩
  have hRA : ∀ u, R u ⊆ A (u - 1) := by
    intro u ω ⟨n, hn⟩
    exact ⟨n, by have := (capital_nonpos_iff _ _ (hMω ω) u n).1 hn; linarith⟩
  have hmono : ∀ S T : Set Ω, S ⊆ T → (μ S).toReal ≤ (μ T).toReal :=
    fun S T h => ENNReal.toReal_mono (measure_ne_top μ T) (measure_mono h)
  have h1 : Tendsto (fun u : ℝ => u - 1) atTop atTop := by
    simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_id
  have hup : Tendsto (fun u : ℝ => (u / (u - 1)) ^ β * ((u - 1) ^ β * (μ (A (u - 1))).toReal))
      atTop (𝓝 (1 * C)) := (ratio_tendsto β).mul (hC.comp h1)
  rw [one_mul] at hup
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hC hup ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
    exact mul_le_mul_of_nonneg_left (hmono _ _ (hAR u)) (Real.rpow_nonneg hu β)
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with u hu
    have hu1 : 0 < u - 1 := by linarith
    have hu0 : 0 ≤ u := by linarith
    have hsplit : u ^ β = (u / (u - 1)) ^ β * (u - 1) ^ β := by
      rw [← Real.mul_rpow (div_nonneg hu0 hu1.le) hu1.le, div_mul_cancel₀ _ hu1.ne']
    calc u ^ β * (μ (R u)).toReal ≤ u ^ β * (μ (A (u - 1))).toReal :=
          mul_le_mul_of_nonneg_left (hmono _ _ (hRA u)) (Real.rpow_nonneg hu0 β)
      _ = (u / (u - 1)) ^ β * ((u - 1) ^ β * (μ (A (u - 1))).toReal) := by
          rw [hsplit]; ring
