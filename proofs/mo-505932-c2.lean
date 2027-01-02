import OMAStatements.S_mo_505932_c2
import Mathlib

open MeasureTheory Set OMA.S_mo_505932_c2

namespace M2Gao

lemma gao_ae (t : ℝ) :
    (gao t : ℝ → ℝ) =ᵐ[μ01] (Icc (0 : ℝ) t).indicator fun _ => (1 : ℝ) :=
  indicatorConstLp_coeFn

lemma gao_sub {s t : ℝ} (hst : s < t) :
    gao t - gao s = indicatorConstLp ⊤ ((measurableSet_Icc (a := (0 : ℝ)) (b := t)).diff
      (measurableSet_Icc (a := (0 : ℝ)) (b := s))) (measure_ne_top μ01 _) (1 : ℝ) := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (gao t) (gao s),
    gao_ae t, gao_ae s,
    (indicatorConstLp_coeFn : ⇑(indicatorConstLp ⊤ ((measurableSet_Icc (a := (0 : ℝ)) (b := t)).diff
      (measurableSet_Icc (a := (0 : ℝ)) (b := s))) (measure_ne_top μ01 _) (1 : ℝ)) =ᵐ[μ01] _)]
    with x h1 h2 h3 h4
  rw [h1, Pi.sub_apply, h2, h3, h4]
  by_cases hxs : x ∈ Icc (0 : ℝ) s
  · have hxt : x ∈ Icc (0 : ℝ) t := ⟨hxs.1, hxs.2.trans hst.le⟩
    simp [indicator_of_mem hxt, hxs]
  · by_cases hxt : x ∈ Icc (0 : ℝ) t
    · simp [hxs, hxt]
    · simp [indicator_of_notMem hxs, hxt]

lemma norm_sub_lt {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) (hst : s < t) :
    ‖gao t - gao s‖ = 1 := by
  rw [gao_sub hst, norm_indicatorConstLp_top]
  · simp
  · rw [Measure.restrict_apply' measurableSet_Icc]
    have hsub : Ioc s t ⊆ (Icc (0 : ℝ) t \ Icc (0 : ℝ) s) ∩ Icc (0 : ℝ) 1 := by
      intro x hx
      refine ⟨⟨⟨hs.1.trans hx.1.le, hx.2⟩, fun h => ?_⟩, ⟨hs.1.trans hx.1.le, hx.2.trans ht.2⟩⟩
      exact absurd h.2 (not_le.mpr hx.1)
    intro h0
    have := measure_mono (μ := volume) hsub
    rw [h0, Real.volume_Ioc] at this
    have : ENNReal.ofReal (t - s) = 0 := le_antisymm this (zero_le)
    rw [ENNReal.ofReal_eq_zero] at this
    linarith

lemma norm_sub_ne {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) (hst : s ≠ t) :
    ‖gao s - gao t‖ = 1 := by
  rcases lt_or_gt_of_ne hst with h | h
  · rw [norm_sub_rev]; exact norm_sub_lt hs ht h
  · exact norm_sub_lt ht hs h

lemma not_aesm : ¬ AEStronglyMeasurable gao μ01 := by
  intro hf
  obtain ⟨T, hT, hae⟩ := hf.isSeparable_ae_range
  obtain ⟨c, hc, hTc⟩ := hT
  set A : Set ℝ := Icc (0 : ℝ) 1 ∩ {x | gao x ∈ T} with hA
  have hpick : ∀ x ∈ A, ∃ d ∈ c, dist (gao x) d < 1 / 2 := by
    intro x hx
    exact Metric.mem_closure_iff.mp (hTc hx.2) (1 / 2) (by norm_num)
  choose! d hdc hdd using hpick
  have hAc : A.Countable := by
    refine (MapsTo.countable_of_injOn (f := d) (t := c) (fun x hx => hdc x hx) ?_ hc)
    intro x hx y hy hxy
    by_contra hne
    have h1 := norm_sub_ne hx.1 hy.1 hne
    have h2 : dist (gao x) (gao y) < 1 := by
      calc dist (gao x) (gao y) ≤ dist (gao x) (d x) + dist (d x) (gao y) := dist_triangle _ _ _
        _ = dist (gao x) (d x) + dist (gao y) (d y) := by rw [hxy, dist_comm (d y)]
        _ < 1 / 2 + 1 / 2 := add_lt_add (hdd x hx) (hdd y hy)
        _ = 1 := by norm_num
    rw [dist_eq_norm, h1] at h2
    exact lt_irrefl _ h2
  have hA0 : volume A = 0 := hAc.measure_zero _
  have hbad : μ01 {x | gao x ∉ T} = 0 := ae_iff.mp hae
  have hgood : μ01 {x | gao x ∈ T} = 0 := by
    rw [Measure.restrict_apply' measurableSet_Icc]
    have : {x | gao x ∈ T} ∩ Icc (0 : ℝ) 1 = A := by rw [hA, inter_comm]
    rw [this, hA0]
  have huniv : μ01 univ ≤ μ01 {x | gao x ∈ T} + μ01 {x | gao x ∉ T} := by
    calc μ01 univ = μ01 ({x | gao x ∈ T} ∪ {x | gao x ∉ T}) := by
          congr 1; ext x; simp [em]
      _ ≤ _ := measure_union_le _ _
  rw [hgood, hbad, add_zero, Measure.restrict_apply MeasurableSet.univ, univ_inter,
    Real.volume_Icc] at huniv
  norm_num at huniv

end M2Gao

theorem OMA.solution : type_of% @OMA.S_mo_505932_c2.main := by
  refine ⟨?_, fun s hs t ht hst => M2Gao.norm_sub_ne hs ht hst, M2Gao.not_aesm⟩
  have hset : MeasurableSet {p : ℝ × ℝ | p.2 ∈ Icc (0 : ℝ) p.1} := by
    have : {p : ℝ × ℝ | p.2 ∈ Icc (0 : ℝ) p.1} = {p | 0 ≤ p.2} ∩ {p | p.2 ≤ p.1} := by
      ext p; simp [Icc]
    rw [this]
    exact (measurableSet_le measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd measurable_fst)
  have : (fun p : ℝ × ℝ => (Icc (0 : ℝ) p.1).indicator (fun _ => (1 : ℝ)) p.2) =
      {p : ℝ × ℝ | p.2 ∈ Icc (0 : ℝ) p.1}.indicator (fun _ => (1 : ℝ)) := by
    ext p; simp only [indicator]; rfl
  rw [this]
  exact measurable_const.indicator hset
