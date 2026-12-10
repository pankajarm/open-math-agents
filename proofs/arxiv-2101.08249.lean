import OMAStatements.S_arxiv_2101_08249
import Mathlib

namespace OMA.P2101

open Filter Topology

lemma tangent {f : ℝ → ℝ} (hc : ConvexOn ℝ Set.univ f) (hd : Differentiable ℝ f) (x z : ℝ) :
    f x + deriv f x * (z - x) ≤ f z := by
  rcases lt_trichotomy x z with h | h | h
  · have := hc.deriv_le_slope (Set.mem_univ x) (Set.mem_univ z) h (hd x)
    rw [slope_def_field, le_div_iff₀ (by linarith)] at this
    linarith
  · subst h; simp
  · have := hc.slope_le_deriv (Set.mem_univ z) (Set.mem_univ x) h (hd x)
    rw [slope_def_field, div_le_iff₀ (by linarith)] at this
    nlinarith

lemma legendre_eq {f : ℝ → ℝ} (hc : ConvexOn ℝ Set.univ f) (hd : Differentiable ℝ f) (x : ℝ) :
    OMA.S_arxiv_2101_08249.legendre f (deriv f x) = ((x * deriv f x - f x : ℝ) : EReal) := by
  unfold OMA.S_arxiv_2101_08249.legendre
  apply le_antisymm
  · refine iSup_le fun z => EReal.coe_le_coe_iff.2 ?_
    have := tangent hc hd x z
    nlinarith
  · exact le_iSup (fun z : ℝ => ((z * deriv f x - f z : ℝ) : EReal)) x

lemma inv_sq_tendsto (c : ℝ) : Tendsto (fun x : ℝ => c / x ^ 2) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)

end OMA.P2101

open OMA.P2101 Filter Topology in
theorem OMA.solution : type_of% @OMA.S_arxiv_2101_08249.main := by
  intro f hc hd hlim
  have key : Tendsto (fun x : ℝ => (x * deriv f x - f x) / x ^ 2) atTop (𝓝 0) := by
    have h2 : Tendsto (fun x : ℝ => f (2 * x) / (2 * x) ^ 2) atTop (𝓝 0) :=
      hlim.comp (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
    have hU : Tendsto (fun x : ℝ => 4 * (f (2 * x) / (2 * x) ^ 2) - 2 * (f x / x ^ 2))
        atTop (𝓝 0) := by
      have := (h2.const_mul 4).sub (hlim.const_mul 2)
      simpa using this
    have hL : Tendsto (fun x : ℝ => (-f 0) / x ^ 2) atTop (𝓝 0) := inv_sq_tendsto _
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hL hU ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      have t := tangent hc hd x 0
      apply div_le_div_of_nonneg_right _ (by positivity)
      nlinarith
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      have t := tangent hc hd x (2 * x)
      have e : 4 * (f (2 * x) / (2 * x) ^ 2) - 2 * (f x / x ^ 2) =
          (f (2 * x) - 2 * f x) / x ^ 2 := by
        field_simp; ring
      rw [e]
      apply div_le_div_of_nonneg_right _ (by positivity)
      nlinarith
  have hE := (continuous_coe_real_ereal.tendsto 0).comp key
  refine hE.congr' (Eventually.of_forall fun x => ?_)
  simp only [Function.comp_apply]
  rw [legendre_eq hc hd x, EReal.coe_div]
