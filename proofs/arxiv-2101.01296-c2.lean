import OMAStatements.S_arxiv_2101_01296_c2
import Mathlib

namespace SNU

open Filter Topology MeasureTheory OMA.S_arxiv_2101_01296_c2

lemma pot_lt {u : ℝ → ℝ} (hpos : ∀ r, 0 < r → 0 < u r)
    (hi : IntegrableOn (fun s => s ^ 2 * u s ^ 2) (Set.Ioi 0)) {r : ℝ} (hr : 0 < r) :
    potential u r < (∫ s in Set.Ioi (0 : ℝ), s ^ 2 * u s ^ 2) / r := by
  have hi1 : IntegrableOn (fun s => s ^ 2 * u s ^ 2 / r) (Set.Ioi 0) := hi.div_const r
  have hi2 : IntegrableOn (fun s => s ^ 2 * u s ^ 2 / max r s) (Set.Ioi 0) := by
    refine Integrable.mono' hi1 ?_ ?_
    · simp only [div_eq_mul_inv]
      refine hi.aestronglyMeasurable.mul ?_
      exact (measurable_const.max measurable_id).inv.aestronglyMeasurable
    · refine Eventually.of_forall fun s => ?_
      have h1 : 0 < max r s := lt_max_of_lt_left hr
      rw [Real.norm_of_nonneg (by positivity)]
      exact div_le_div_of_nonneg_left (by positivity) hr (le_max_left _ _)
  rw [potential, ← integral_div, ← sub_pos, ← integral_sub hi1 hi2]
  refine (integral_pos_iff_support_of_nonneg (f := fun s => s ^ 2 * u s ^ 2 / r - s ^ 2 * u s ^ 2 / max r s) ?_ (Integrable.sub (f := fun s => s ^ 2 * u s ^ 2 / r) (g := fun s => s ^ 2 * u s ^ 2 / max r s) hi1 hi2)).2 ?_
  rotate_left
  · refine lt_of_lt_of_le ?_ (measure_mono (s := Set.Ioi r) ?_)
    · rw [Measure.restrict_apply measurableSet_Ioi, Set.inter_eq_left.2 (Set.Ioi_subset_Ioi hr.le)]
      simp
    · intro s hs
      have hs' : r < s := hs
      have h0 : 0 < s := hr.trans hs'
      have hu := hpos s h0
      rw [Function.mem_support, max_eq_right hs'.le]
      have : s ^ 2 * u s ^ 2 / s < s ^ 2 * u s ^ 2 / r :=
        div_lt_div_of_pos_left (by positivity) hr hs'
      exact (sub_pos.2 this).ne'
  · intro s
    have : s ^ 2 * u s ^ 2 / max r s ≤ s ^ 2 * u s ^ 2 / r :=
      div_le_div_of_nonneg_left (by positivity) hr (le_max_left _ _)
    simpa using this

lemma mass_gt {u u1 u2 : ℝ → ℝ} (h : IsPositiveRadialSolution u u1 u2) :
    2 < ∫ s in Set.Ioi (0 : ℝ), s ^ 2 * u s ^ 2 := by
  by_contra hm
  rw [not_lt] at hm
  set m := ∫ s in Set.Ioi (0 : ℝ), s ^ 2 * u s ^ 2 with hmdef
  set W : ℝ → ℝ := fun r => r ^ 2 * Real.exp (-r) * (u1 r + u r) with hW
  have hWd : ∀ r, 0 < r → HasDerivAt W
      (r ^ 2 * Real.exp (-r) * u r * (2 / r - potential u r)) r := by
    intro r hr
    have he : HasDerivAt (fun r : ℝ => Real.exp (-r)) (-Real.exp (-r)) r := by
      simpa using (hasDerivAt_neg r).exp
    have h1 := ((hasDerivAt_pow 2 r).mul he).mul ((h.deriv_two r hr).add (h.deriv_one r hr))
    refine h1.congr_deriv ?_
    have e : u2 r = u r - potential u r * u r - 2 / r * u1 r := by linarith [h.equation r hr]
    simp only [Pi.mul_apply, Pi.add_apply]
    rw [e]
    field_simp
    push_cast
    ring
  have hWp : ∀ r, 0 < r → 0 < r ^ 2 * Real.exp (-r) * u r * (2 / r - potential u r) := by
    intro r hr
    have h1 := pot_lt h.pos h.finite_mass hr
    have h2 : m / r ≤ 2 / r := div_le_div_of_nonneg_right hm hr.le
    have h3 := h.pos r hr
    have h4 : 0 < 2 / r - potential u r := by linarith
    positivity
  have hmono : StrictMonoOn W (Set.Ioi 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioi 0) ?_ ?_
    · intro r hr; exact (hWd r hr).continuousAt.continuousWithinAt
    · intro r hr
      rw [interior_Ioi] at hr
      rw [(hWd r hr).deriv]; exact hWp r hr
  obtain ⟨B, hB⟩ := h.bounded
  have hbd : ∀ r, 0 < r → ‖W r‖ ≤ r ^ 2 * Real.exp (-r) * (2 * B) := by
    intro r hr
    rw [hW, norm_mul, Real.norm_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [Real.norm_eq_abs]
    linarith [abs_add_le (u1 r) (u r), (hB r hr).1, (hB r hr).2]
  have h0 : Tendsto W (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun r => r ^ 2 * Real.exp (-r) * (2 * B)) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with r hr using hbd r hr
    · have : Continuous fun r : ℝ => r ^ 2 * Real.exp (-r) * (2 * B) := by fun_prop
      have h1 := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      simpa using h1
  have hinf : Tendsto W atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun r => r ^ 2 * Real.exp (-r) * (2 * B)) ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with r hr using hbd r hr
    · have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).mul_const (2 * B)
      simpa using h1
  have a1 : 0 ≤ W 1 := by
    refine le_of_tendsto h0 ?_
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with r hr
    exact (hmono hr.1 (Set.mem_Ioi.2 one_pos) hr.2).le
  have a2 : W 2 ≤ 0 := by
    refine ge_of_tendsto hinf ?_
    filter_upwards [eventually_gt_atTop 2] with r hr
    exact (hmono (Set.mem_Ioi.2 two_pos) (Set.mem_Ioi.2 (two_pos.trans hr)) hr).le
  have a3 := hmono (Set.mem_Ioi.2 (one_pos (α := ℝ))) (Set.mem_Ioi.2 two_pos) one_lt_two
  linarith

end SNU

theorem OMA.solution : type_of% @OMA.S_arxiv_2101_01296_c2.main := by
  intro u u1 u2 h
  have h1 := SNU.mass_gt h
  have h2 : 8 * Real.pi < OMA.S_arxiv_2101_01296_c2.mass u := by
    rw [OMA.S_arxiv_2101_01296_c2.mass]
    nlinarith [Real.pi_pos]
  refine ⟨h2, fun A hA => ?_⟩
  set M := OMA.S_arxiv_2101_01296_c2.mass u
  have hp : 0 < 8 * Real.pi := by positivity
  have h3 : 0 < M / (8 * Real.pi) - 1 := by
    rw [sub_pos, lt_div_iff₀ hp]; linarith
  have e : ∀ r : ℝ, 0 < r → A * r ^ (M / (8 * Real.pi) - 1) = A / r ^ (1 - M / (8 * Real.pi)) := by
    intro r hr
    rw [div_eq_mul_inv A, ← Real.rpow_neg hr.le, neg_sub]
  constructor
  · intro r hr s hs hrs
    have hr' : 0 < r := hr
    have hs' : 0 < s := hs
    simp only
    rw [← e r hr', ← e s hs']
    exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hr'.le hrs h3) hA
  · refine ((tendsto_rpow_atTop h3).const_mul_atTop hA).congr' ?_
    filter_upwards [Filter.eventually_gt_atTop 0] with r hr using e r hr
