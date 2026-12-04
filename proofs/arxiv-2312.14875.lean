import OMAStatements.S_arxiv_2312_14875
import Mathlib

open Filter Topology in
open scoped Matrix.Norms.Operator in
theorem OMA.solution : type_of% @OMA.S_arxiv_2312_14875.main := by
  intro n G
  constructor
  · intro h
    have hn : Tendsto (fun k : ℕ => ‖G ^ k‖) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.1 h
    obtain ⟨k, hk⟩ := ((hn.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))).and
      (eventually_ge_atTop 1)).exists
    apply spectrum.spectralRadius_lt_of_forall_lt_of_nonempty (spectrum.nonempty G)
    intro z hz
    have hzk : z ^ k ∈ spectrum ℂ (G ^ k) := spectrum.pow_image_subset G k ⟨z, hz, rfl⟩
    have h1 : ‖z ^ k‖ ≤ ‖G ^ k‖ := spectrum.norm_le_norm_of_mem hzk
    have h2 : ‖z‖ ^ k < 1 := by
      rw [← norm_pow]; exact lt_of_le_of_lt h1 hk.1
    have h3 : ‖z‖ < 1 := (pow_lt_one_iff_of_nonneg (norm_nonneg z) (by omega)).1 h2
    have h4 : ‖z‖₊ < 1 := by
      rw [← NNReal.coe_lt_coe]; simpa using h3
    exact_mod_cast h4
  · intro h
    have hg := spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius G
    obtain ⟨r, hr1, hr2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 h
    have hr1' : (r : ℝ) < 1 := by exact_mod_cast hr2
    have hr0 : (0 : ℝ) < r := by
      have : (0 : ENNReal) < r := lt_of_le_of_lt zero_le hr1
      exact_mod_cast this
    have hev : ∀ᶠ k : ℕ in atTop, ‖G ^ k‖ ≤ (r : ℝ) ^ k := by
      filter_upwards [hg.eventually (gt_mem_nhds hr1), eventually_ge_atTop 1] with k hk hk1
      rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff hr0] at hk
      have hk0 : k ≠ 0 := by omega
      have e : ‖G ^ k‖ = (‖G ^ k‖ ^ (1 / k : ℝ)) ^ k := by
        rw [one_div, Real.rpow_inv_natCast_pow (norm_nonneg _) hk0]
      rw [e]
      exact pow_le_pow_left₀ (Real.rpow_nonneg (norm_nonneg _) _) hk.le k
    have ht : Tendsto (fun k : ℕ => ‖G ^ k‖) atTop (𝓝 0) :=
      squeeze_zero' (Eventually.of_forall fun k => norm_nonneg _) hev
        (tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1')
    exact tendsto_zero_iff_norm_tendsto_zero.2 ht
