import OMAStatements.S_mo_445584
import Mathlib

namespace OMA.W213

open MeasureTheory Metric Filter Topology
open scoped ContDiff

theorem quad_lb {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (hd : 1 ≤ d)
    (hf : ContDiffOn ℝ ∞ f (ball 0 1))
    (hmin : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 1, f 0 ≤ f x)
    (hH : ∀ v : EuclideanSpace ℝ (Fin d), v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ f) 0 v v) :
    ∃ c > 0, ∃ r > 0, r ≤ 1 ∧ ∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ < r →
      f 0 + c * ‖x‖ ^ 2 ≤ f x := by
  set H := fderiv ℝ (fderiv ℝ f) 0
  have hB : IsOpen (ball (0 : EuclideanSpace ℝ (Fin d)) 1) := isOpen_ball
  have hdiff : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 1, HasFDerivAt f (fderiv ℝ f y) y := by
    intro y hy
    exact ((hf.contDiffAt (hB.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
  have hD0 : fderiv ℝ f 0 = 0 := by
    apply IsLocalMin.fderiv_eq_zero
    filter_upwards [hB.mem_nhds (mem_ball_self one_pos)] with y hy using hmin y hy
  have hH' : HasFDerivAt (fderiv ℝ f) H 0 := by
    have h1 : ContDiffAt ℝ ∞ f 0 := hf.contDiffAt (hB.mem_nhds (mem_ball_self one_pos))
    have h2 : ContDiffAt ℝ 1 (fderiv ℝ f) 0 := h1.fderiv_right (m := 1) (WithTop.coe_le_coe.2 le_top)
    exact (h2.differentiableAt (by simp)).hasFDerivAt
  -- minimum on the sphere
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := by
    have : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
    apply Module.nontrivial_of_finrank_pos (R := ℝ); omega
  obtain ⟨v0, hv0, hmin0⟩ := (isCompact_sphere (0 : EuclideanSpace ℝ (Fin d)) 1).exists_isMinOn
    (NormedSpace.sphere_nonempty.2 zero_le_one)
    (show Continuous (fun v : EuclideanSpace ℝ (Fin d) => H v v) by fun_prop).continuousOn
  set m := H v0 v0
  have hv0ne : v0 ≠ 0 := by
    intro h; rw [h] at hv0; simp at hv0
  have hm : 0 < m := hH v0 hv0ne
  have hHv : ∀ v : EuclideanSpace ℝ (Fin d), m * ‖v‖ ^ 2 ≤ H v v := by
    intro v
    by_cases hv : v = 0
    · simp [hv]
    have hn : 0 < ‖v‖ := norm_pos_iff.2 hv
    have hu : ‖v‖⁻¹ • v ∈ sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
      simp [norm_smul, hn.ne']
    have := hmin0 hu
    change m ≤ H (‖v‖⁻¹ • v) (‖v‖⁻¹ • v) at this
    simp only [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul] at this
    have e : H v v = ‖v‖ ^ 2 * (‖v‖⁻¹ * (‖v‖⁻¹ * H v v)) := by
      field_simp
    rw [e]
    have := mul_le_mul_of_nonneg_left this (sq_nonneg ‖v‖)
    linarith
  -- little o
  have hlo := hH'.isLittleO
  have hev := hlo.def (half_pos hm)
  obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨m / 4, by positivity, min δ 1, lt_min hδ one_pos, min_le_right _ _, ?_⟩
  intro x hx
  have hxδ : ‖x‖ < δ := lt_of_lt_of_le hx (min_le_left _ _)
  have hx1 : ‖x‖ < 1 := lt_of_lt_of_le hx (min_le_right _ _)
  have hmem : ∀ t ∈ Set.Icc (0 : ℝ) 1, t • x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 1 := by
    intro t ht
    rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    nlinarith [norm_nonneg x, ht.2]
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => f (s • x) - m / 4 * s ^ 2 * ‖x‖ ^ 2)
      (fderiv ℝ f (t • x) x - m / 4 * (2 * t) * ‖x‖ ^ 2) t := by
    intro t ht
    have h1 : HasDerivAt (fun s : ℝ => s • x) x t := by
      simpa using (hasDerivAt_id t).smul_const x
    have h2 := (hdiff _ (hmem t ht)).comp_hasDerivAt t h1
    have h3 : HasDerivAt (fun s : ℝ => m / 4 * s ^ 2 * ‖x‖ ^ 2) (m / 4 * (2 * t) * ‖x‖ ^ 2) t := by
      have := ((hasDerivAt_pow 2 t).const_mul (m / 4)).mul_const (‖x‖ ^ 2)
      simpa using this
    exact h2.sub h3
  have hmono : MonotoneOn (fun s : ℝ => f (s • x) - m / 4 * s ^ 2 * ‖x‖ ^ 2) (Set.Icc 0 1) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
      (f' := fun t => fderiv ℝ f (t • x) x - m / 4 * (2 * t) * ‖x‖ ^ 2)
    · intro t ht; exact (hderiv t ht).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      exact (hderiv t (Set.Ioo_subset_Icc_self ht)).hasDerivWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have htx : t • x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) δ := by
        rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos ht.1]
        nlinarith [norm_nonneg x, ht.2]
      have hb := hδ' (by simpa [dist_eq_norm] using htx)
      simp only [hD0, sub_zero] at hb
      have hb2 : |(fderiv ℝ f (t • x) - H (t • x)) x| ≤ m / 2 * ‖t • x‖ * ‖x‖ := by
        rw [← Real.norm_eq_abs]
        exact ((fderiv ℝ f (t • x) - H (t • x)).le_opNorm x).trans
          (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht.1] at hb2
      simp only [ContinuousLinearMap.sub_apply, map_smul, ContinuousLinearMap.smul_apply,
        smul_eq_mul] at hb2
      have := hHv x
      have hab := (abs_le.1 hb2).1
      nlinarith [mul_le_mul_of_nonneg_left this ht.1.le]
  have := hmono ⟨le_refl 0, zero_le_one⟩ ⟨zero_le_one, le_refl 1⟩ zero_le_one
  simp at this
  linarith

end OMA.W213

namespace OMA.W213
open MeasureTheory Metric Filter Topology
open scoped ContDiff

theorem pos_off {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (hf : ContDiffOn ℝ ∞ f (ball 0 1))
    (hnn : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 1, 0 ≤ f x)
    (hcrit : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 1, x ≠ 0 → fderiv ℝ f x ≠ 0) :
    ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 1, x ≠ 0 → 0 < f x := by
  intro x hx hx0
  rcases (hnn x hx).lt_or_eq with h | h
  · exact h
  exfalso
  apply hcrit x hx hx0
  apply IsLocalMin.fderiv_eq_zero
  filter_upwards [isOpen_ball.mem_nhds hx] with y hy
  rw [← h]; exact hnn y hy

theorem aux : ∀ (d : ℕ) (a : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ),
    0 < a → a < d / 2 →
    ContDiffOn ℝ ∞ f (ball 0 1) →
    (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 1, 0 ≤ f x) →
    (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 1, f 0 ≤ f x) →
    (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 1, x ≠ 0 → fderiv ℝ f x ≠ 0) →
    (∀ v : EuclideanSpace ℝ (Fin d), v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ f) 0 v v) →
    LocallyIntegrableOn (fun x => f x ^ (-a)) (ball 0 1) volume := by
  intro d a f ha had hf hnn hmin hcrit hH
  have hd : 1 ≤ d := by
    rcases Nat.eq_zero_or_pos d with h | h
    · subst h; simp at had; linarith
    · exact h
  have hfc : ContinuousOn f (ball 0 1) := hf.continuousOn
  have hpos := pos_off f hf hnn hcrit
  rcases (hnn 0 (mem_ball_self one_pos)).lt_or_eq with h0 | h0
  · apply ContinuousOn.locallyIntegrableOn _ measurableSet_ball
    intro x hx
    exact (hfc x hx).rpow_const (Or.inl (lt_of_lt_of_le h0 (hmin x hx)).ne')
  -- f 0 = 0
  set U : Set (EuclideanSpace ℝ (Fin d)) := ball 0 1 \ {0}
  have hU : IsOpen U := isOpen_ball.sdiff isClosed_singleton
  have hgc : ContinuousOn (fun x => f x ^ (-a)) U := by
    intro x hx
    exact (hfc x hx.1).mono Set.diff_subset |>.rpow_const (Or.inl (hpos x hx.1 hx.2).ne')
  have hgU := hgc.locallyIntegrableOn hU.measurableSet (μ := volume)
  obtain ⟨c, hc, r, hr, hr1, hlb⟩ := quad_lb f hd hf hmin hH
  have hball : IntegrableOn (fun x => f x ^ (-a)) (ball 0 r) volume := by
    have hsub : ball (0 : EuclideanSpace ℝ (Fin d)) r ⊆ ball 0 1 := ball_subset_ball hr1
    have hmeas : AEStronglyMeasurable (fun x => f x ^ (-a)) (volume.restrict (ball 0 r)) :=
      ((hfc.mono hsub).aestronglyMeasurable measurableSet_ball).aemeasurable.pow_const (-a)
        |>.aestronglyMeasurable
    have hint := integrableOn_ball_of_norm_le_rpow (μ := volume) (r := r)
      (f := (ball (0 : EuclideanSpace ℝ (Fin d)) r).indicator (fun x => f x ^ (-a)))
      (C := c ^ (-a)) (α := 2 * a) (by simpa using hd) (by simp; linarith)
      ?_ ((aestronglyMeasurable_indicator_iff measurableSet_ball).2 hmeas)
    · refine hint.congr_fun ?_ measurableSet_ball
      intro x hx; simp [Set.indicator_of_mem hx]
    · rw [ae_restrict_iff' measurableSet_ball]
      refine Filter.Eventually.of_forall (fun x hx => ?_)
      rw [Set.indicator_of_mem hx]
      have hxr : ‖x‖ < r := mem_ball_zero_iff.1 hx
      by_cases hx0 : x = 0
      · subst hx0; rw [h0.symm, Real.zero_rpow (by linarith)]; simp
          [Real.zero_rpow (show -(2 * a) ≠ 0 by linarith)]
      have hn : 0 < ‖x‖ := norm_pos_iff.2 hx0
      have hlx := hlb x hxr
      rw [← h0, zero_add] at hlx
      have hp : 0 < c * ‖x‖ ^ 2 := by positivity
      have hfx : 0 < f x := lt_of_lt_of_le hp hlx
      rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hfx _)]
      calc f x ^ (-a) ≤ (c * ‖x‖ ^ 2) ^ (-a) :=
            Real.rpow_le_rpow_of_nonpos hp hlx (by linarith)
        _ = c ^ (-a) * ‖x‖ ^ (-(2 * a)) := by
            rw [Real.mul_rpow hc.le (by positivity), ← Real.rpow_natCast,
              ← Real.rpow_mul hn.le]
            congr 2; push_cast; ring
  intro x hx
  by_cases hx0 : x = 0
  · subst hx0
    exact ⟨ball 0 r, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds 0 hr), hball⟩
  · have hxU : x ∈ U := ⟨hx, hx0⟩
    refine (hgU x hxU).filter_mono ?_
    rw [hU.nhdsWithin_eq hxU]
    exact nhdsWithin_le_nhds

end OMA.W213

open MeasureTheory Metric in
theorem OMA.solution : type_of% @OMA.S_mo_445584.main := OMA.W213.aux
