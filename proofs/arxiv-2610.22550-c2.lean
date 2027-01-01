import OMAStatements.S_arxiv_2610_22550_c2
import Mathlib

open MeasureTheory ProbabilityTheory Set Topology OMA.S_arxiv_2610_22550_c2
open scoped ContDiff BoundedContinuousFunction NNReal

namespace LPCVar

lemma integrable_id' {μ : Measure ℝ} (h : CompactProb μ) : Integrable (fun x : ℝ => x) μ := by
  obtain ⟨hp, R, hR⟩ := h
  refine Integrable.of_bound (C := R) measurable_id.aestronglyMeasurable ?_
  have : ∀ᵐ x ∂μ, x ∈ Icc (-R) R := hR
  filter_upwards [this] with x hx
  exact abs_le.2 hx

lemma bary_add {μ : Measure ℝ} (h : CompactProb μ) (a : ℝ) :
    bary (μ.map (fun x => x + a)) = bary μ + a := by
  have := h.1
  unfold bary
  rw [integral_map (by fun_prop) (by fun_prop), integral_add (integrable_id' h) (integrable_const _)]
  simp

lemma obs_add {μ : Measure ℝ} (h : CompactProb μ) (a : ℝ) :
    obs (μ.map (fun x => x + a)) = obs μ := by
  unfold obs
  rw [bary_add h, integral_map (by fun_prop) (by fun_prop)]
  simp

lemma obs_nonneg (μ : Measure ℝ) : 0 ≤ obs μ := integral_nonneg fun _ => sq_nonneg _

/-- The pushforward of `ϑ` by a map that is a dilation about the barycenter almost everywhere. -/
lemma dil {ϑ : Measure ℝ} (h : CompactProb ϑ) {X : ℝ → ℝ} (hX : Continuous X) {l : ℝ}
    (he : ∀ᵐ x ∂ϑ, X x = bary ϑ + l * (x - bary ϑ)) :
    bary (ϑ.map X) = bary ϑ ∧ obs (ϑ.map X) = l ^ 2 * obs ϑ := by
  have := h.1
  have h1 : bary (ϑ.map X) = bary ϑ := by
    conv_lhs => unfold bary
    have hi : Integrable (fun x : ℝ => l * (x - bary ϑ)) ϑ :=
      ((integrable_id' h).sub (integrable_const _)).const_mul _
    rw [integral_map hX.aemeasurable (by fun_prop), integral_congr_ae he,
      integral_add (integrable_const _) hi,
      integral_const_mul, integral_sub (integrable_id' h) (integrable_const _)]
    simp [bary]
  refine ⟨h1, ?_⟩
  unfold obs
  rw [h1, integral_map hX.aemeasurable (by fun_prop), ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [he] with x hx
  rw [hx]; ring

/-- Global flow on `[0,1]` of a bounded Lipschitz field. -/
lemma flow (f : ℝ → ℝ) (K M : ℝ≥0) (hL : LipschitzWith K f) (hM : ∀ x, ‖f x‖ ≤ M) (q : ℝ) :
    ∃ α : ℝ → ℝ, α 0 = q ∧ ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt α (f (α t)) (Icc 0 1) t := by
  have hP : IsPicardLindelof (fun _ => f) (tmin := 0) (tmax := 1) ⟨0, by simp⟩ q M 0 M K :=
    { lipschitzOnWith := fun _ _ => hL.lipschitzOnWith
      continuousOn := fun _ _ => continuousOn_const
      norm_le := fun _ _ x _ => hM x
      mul_max_le := by simp }
  exact hP.exists_eq_forall_mem_Icc_hasDerivWithinAt₀

lemma toIci {α : ℝ → ℝ} {d t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) (h : HasDerivWithinAt α d (Icc 0 1) t) :
    HasDerivWithinAt α d (Ici t) t :=
  (h.mono (Icc_subset_Icc_left ht.1)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE ht.2)

/-- The characteristics of the cut-off field for a small constant control `e`. -/
lemma construct {ϑ : Measure ℝ} (h : CompactProb ϑ) {R d e : ℝ} (hR : ∀ᵐ x ∂ϑ, |x - bary ϑ| ≤ 2 * R)
    {η : ℝ → ℝ} (hs : ContDiff ℝ ∞ η) (hc : HasCompactSupport η)
    (h1 : ∀ r, |r| ≤ d → η r = 1) (he : ∀ t ∈ Icc (0 : ℝ) 1, Real.exp (e * t) * (2 * R) ≤ d) :
    ∃ D : ℝ → (ℝ →ᵇ ℝ), IsDisplacement (fun _ : Fin 1 => VR η) ϑ 1 (fun _ _ => e) D ∧
      obs (ϑ.map (fun x => x + D 1 x)) = Real.exp e ^ 2 * obs ϑ := by
  set b := bary ϑ with hb
  set f : ℝ → ℝ := fun x => e * ((x - b) * η (x - b)) with hf
  have hcs : ContDiff ℝ 1 (fun r : ℝ => r * η r) := contDiff_id.mul (hs.of_le (by simp))
  have hcc : HasCompactSupport (fun r : ℝ => r * η r) := hc.mul_left
  obtain ⟨K, hK⟩ := hcs.lipschitzWith_of_hasCompactSupport hcc (by simp)
  obtain ⟨M, hM⟩ := hcc.exists_bound_of_continuous hcs.continuous
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hfL : LipschitzWith (‖e‖₊ * K) f := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    have := hK.dist_le_mul (x - b) (y - b)
    simp only [hf, Real.dist_eq, ← mul_sub, abs_mul, NNReal.coe_mul, coe_nnnorm, Real.norm_eq_abs] at *
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    simpa using this
  set L : ℝ≥0 := ‖e‖₊ * ⟨M, hM0⟩ with hLdef
  have hfM : ∀ x, ‖f x‖ ≤ L := fun x => by
    simp only [hf, hLdef, norm_mul, NNReal.coe_mul, coe_nnnorm, NNReal.coe_mk]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    simpa using hM (x - b)
  choose α hα0 hα using flow f _ L hfL hfM
  have hαc : ∀ q, ContinuousOn (α q) (Icc 0 1) := fun q t ht => (hα q t ht).continuousWithinAt
  have hαL : ∀ q, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, |α q t - α q s| ≤ L * |t - s| := by
    intro q s hs t ht
    simpa using (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x hx => hα q x hx) (fun x _ => hfM _) hs ht
  have hcont : ∀ t ∈ Icc (0 : ℝ) 1, Continuous (fun q => α q t) := by
    intro t ht
    refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal (Real.exp ((‖e‖₊ * K : ℝ≥0) * t)))
      fun x y => ?_).continuous
    have := dist_le_of_trajectories_ODE (v := fun _ => f) (fun _ => hfL) (hαc x)
      (fun s hs => toIci hs (hα x s (Ico_subset_Icc_self hs))) (hαc y)
      (fun s hs => toIci hs (hα y s (Ico_subset_Icc_self hs))) (δ := dist x y)
      (by rw [hα0, hα0]) t ht
    rw [Real.coe_toNNReal _ (Real.exp_pos _).le, mul_comm]
    simpa using this
  have hexp : ∀ q, |q - b| ≤ 2 * R → ∀ t ∈ Icc (0 : ℝ) 1, α q t = b + Real.exp (e * t) * (q - b) := by
    intro q hq t ht
    have hder : ∀ s : ℝ, HasDerivAt (fun s => b + Real.exp (e * s) * (q - b))
        (Real.exp (e * s) * e * (q - b)) s := fun s => by
      have := (((hasDerivAt_id s).const_mul e).exp.mul_const (q - b)).const_add b
      simpa using this
    have := dist_le_of_trajectories_ODE (v := fun _ => f) (fun _ => hfL) (hαc q)
      (fun s hs => toIci hs (hα q s (Ico_subset_Icc_self hs)))
      (g := fun s => b + Real.exp (e * s) * (q - b))
      (fun s _ => (hder s).continuousAt.continuousWithinAt)
      (fun s hs => by
        have hη : η (Real.exp (e * s) * (q - b)) = 1 := by
          apply h1
          rw [abs_mul, abs_of_pos (Real.exp_pos _)]
          exact (mul_le_mul_of_nonneg_left hq (Real.exp_pos _).le).trans
            (he s (Ico_subset_Icc_self hs))
        have h2 : f (b + Real.exp (e * s) * (q - b)) = Real.exp (e * s) * e * (q - b) := by
          simp only [hf, add_sub_cancel_left, hη]; ring
        rw [h2]
        exact (hder s).hasDerivWithinAt) (δ := 0) (by simp [hα0]) t ht
    simpa [dist_le_zero] using this
  let p : ℝ → ℝ := fun t => (projIcc (0 : ℝ) 1 zero_le_one t : ℝ)
  have hp : ∀ t, p t ∈ Icc (0 : ℝ) 1 := fun t => (projIcc (0 : ℝ) 1 zero_le_one t).2
  have hpe : ∀ t ∈ Icc (0 : ℝ) 1, p t = t := fun t ht => by
    simp only [p, projIcc_of_mem zero_le_one ht]
  let D : ℝ → (ℝ →ᵇ ℝ) := fun t =>
    BoundedContinuousFunction.ofNormedAddCommGroup (fun q => α q (p t) - q)
      ((hcont _ (hp t)).sub continuous_id) L (fun q => by
        have := hαL q 0 (by simp) (p t) (hp t)
        rw [hα0, sub_zero, abs_of_nonneg (hp t).1] at this
        exact this.trans (mul_le_of_le_one_right L.2 (hp t).2))
  have hD : ∀ t ∈ Icc (0 : ℝ) 1, ∀ q, q + D t q = α q t := fun t ht q => by
    simp [D, hpe t ht]
  have hmap : ∀ t ∈ Icc (0 : ℝ) 1, bary (ϑ.map (fun x => x + D t x)) = b ∧
      obs (ϑ.map (fun x => x + D t x)) = Real.exp (e * t) ^ 2 * obs ϑ := by
    intro t ht
    refine dil h (by fun_prop) ?_
    filter_upwards [hR] with x hx
    rw [hD t ht, hexp x hx t ht]
  refine ⟨D, ⟨?_, ?_⟩, by simpa using (hmap 1 (by simp)).2⟩
  · refine LipschitzOnWith.continuousOn (K := L) (LipschitzOnWith.of_dist_le_mul fun s hs t ht => ?_)
    refine (BoundedContinuousFunction.dist_le (by positivity)).2 fun q => ?_
    have := hαL q t ht s hs
    simpa [D, hpe t ht, hpe s hs, Real.dist_eq] using this
  · intro t ht q
    have hsub : uIcc 0 t ⊆ Icc (0 : ℝ) 1 := by
      rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2
    have heq : ∀ s ∈ uIcc 0 t, f (α q s) =
        ∑ _j : Fin 1, e * VR η (q + D s q) (ϑ.map (fun x => x + D s x)) := fun s hs => by
      have h3 := (hmap s (hsub hs)).1
      simp only [Finset.univ_unique, Finset.sum_singleton, VR, h3]
      simp only [hD s (hsub hs), hf]
    have hci : ContinuousOn (fun s => f (α q s)) (uIcc 0 t) :=
      hfL.continuous.comp_continuousOn ((hαc q).mono hsub)
    refine ⟨(hci.congr fun s hs => (heq s hs).symm).intervalIntegrable, ?_⟩
    rw [← intervalIntegral.integral_congr heq,
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 ((hαc q).mono (by
        rw [← uIcc_of_le ht.1]; exact hsub)) (fun s hs => ?_) hci.intervalIntegrable, hα0]
    · rw [← hD t ht]; ring
    · exact (hα q s ⟨hs.1.le, hs.2.le.trans ht.2⟩).hasDerivAt
        (Icc_mem_nhds hs.1 (hs.2.trans_le ht.2))

lemma exists_margin {R : ℝ} {η : ℝ → ℝ} (h : ∀ᶠ r in 𝓝ˢ (Icc (-(2 * R)) (2 * R)), η r = 1) :
    ∃ δ > 0, ∀ r, |r| ≤ 2 * R + δ → η r = 1 := by
  by_cases hR : 0 ≤ 2 * R
  · obtain ⟨δ, hδ, hs⟩ := (isCompact_Icc.exists_cthickening_subset_open isOpen_interior
      (subset_interior_iff_mem_nhdsSet.2 h))
    refine ⟨δ, hδ, fun r hr => ?_⟩
    suffices hm : r ∈ {x | η x = 1} from hm
    refine interior_subset (hs ?_)
    have : Icc (-(2 * R)) (2 * R) = Metric.closedBall 0 (2 * R) := by
      rw [Real.closedBall_eq_Icc]; simp
    rw [this, cthickening_closedBall hδ.le hR]
    simpa [add_comm] using hr
  · refine ⟨-(2 * R) / 2, by linarith, fun r hr => ?_⟩
    have := abs_nonneg r
    linarith

lemma positive {ϑ : Measure ℝ} (hϑ : IsProbabilityMeasure ϑ) {R : ℝ} (hR : 0 < R)
    (hs : ϑ (Icc (-R) R)ᶜ = 0) {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η)
    (h1 : ∀ᶠ r in 𝓝ˢ (Icc (-(2 * R)) (2 * R)), η r = 1) {U : Set (Fin 1 → ℝ)}
    (hU : Icc (-1) 1 ⊆ U) (hv : 0 < obs ϑ) : LPC U (fun _ => VR η) ϑ obs := by
  have h : CompactProb ϑ := ⟨hϑ, R, hs⟩
  have hsup : ∀ᵐ x ∂ϑ, x ∈ Icc (-R) R := hs
  have hb : |bary ϑ| ≤ R := by
    have := norm_integral_le_of_norm_le_const (μ := ϑ) (f := fun x : ℝ => x) (C := R)
      (by filter_upwards [hsup] with x hx using abs_le.2 hx)
    simpa [bary] using this
  have hR' : ∀ᵐ x ∂ϑ, |x - bary ϑ| ≤ 2 * R := by
    filter_upwards [hsup] with x hx
    have := abs_sub x (bary ϑ)
    have := abs_le.2 hx
    linarith
  obtain ⟨δ, hδ, hη1⟩ := exists_margin h1
  let E : ℝ → ℝ := fun y => Real.log (y / obs ϑ) / 2
  have hE0 : E (obs ϑ) = 0 := by simp [E, hv.ne']
  have hEc : ContinuousAt E (obs ϑ) := by
    refine ContinuousAt.div_const (ContinuousAt.log (by fun_prop) (by simp [hv.ne'])) _
  have hx : ContinuousAt (fun y => Real.exp |E y| * (2 * R)) (obs ϑ) := by fun_prop
  refine ⟨1, one_pos, {y | 0 < y ∧ |E y| < 1 ∧ Real.exp |E y| * (2 * R) < 2 * R + δ}, ?_, ?_⟩
  · refine Filter.inter_mem (lt_mem_nhds hv) (Filter.inter_mem ?_ ?_)
    · exact hEc.abs.eventually_lt_const (by simp [hE0])
    · exact hx.eventually_lt_const (by simp [hE0, hδ])
  · rintro y ⟨hy, hy1, hy2⟩
    obtain ⟨D, hD, hDv⟩ := construct (e := E y) h hR' hη hc hη1 (fun t ht => by
      refine le_trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (by positivity)) hy2.le
      calc E y * t ≤ |E y * t| := le_abs_self _
        _ = |E y| * t := by rw [abs_mul, abs_of_nonneg ht.1]
        _ ≤ |E y| := mul_le_of_le_one_right (abs_nonneg _) ht.2)
    refine ⟨fun _ _ => E y, measurable_const, fun _ => hU ⟨fun _ => ?_, fun _ => ?_⟩, D, hD, ?_⟩
    · exact (abs_lt.1 hy1).1.le
    · exact (abs_lt.1 hy1).2.le
    · rw [hDv, ← Real.exp_nat_mul]
      have : ((2 : ℕ) : ℝ) * E y = Real.log (y / obs ϑ) := by simp only [E]; push_cast; ring
      rw [this, Real.exp_log (by positivity)]
      field_simp

end LPCVar

open LPCVar in
theorem OMA.solution : type_of% @OMA.S_arxiv_2610_22550_c2.main := by
  intro ϑ hϑ R hR hs
  have h : CompactProb ϑ := ⟨hϑ, R, hs⟩
  refine ⟨fun η hη hc h1 => ⟨fun μ hμ q a => ?_, fun U hU => ⟨?_, positive hϑ hR hs hη hc h1 hU⟩⟩, ?_⟩
  · simp only [VR, bary_add hμ, add_sub_add_right_eq_sub]
  · rintro ⟨T, -, N, hN, hy⟩
    by_contra hv
    have h0 : obs ϑ = 0 := le_antisymm (not_lt.1 hv) (obs_nonneg _)
    rw [h0] at hN
    obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhds_iff.1 hN
    obtain ⟨u, -, -, D, -, hD⟩ := hy (-(δ / 2)) (hb (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos] <;> linarith))
    have := obs_nonneg (ϑ.map (fun x => x + D T x))
    linarith
  · rintro m v hv U ⟨T, hT, N, hN, hy⟩
    have hconst : ∀ j q, v j q = v j 0 := fun j q => by
      have := hv j ϑ h 0 q
      simpa using this
    obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhds_iff.1 hN
    obtain ⟨u, -, -, D, hD, hDy⟩ := hy (obs ϑ + δ / 2) (hb (by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos] <;> linarith))
    have hDc : ∀ q, D T q = D T 0 := fun q => by
      rw [(hD.2 T ⟨hT.le, le_rfl⟩ q).2, (hD.2 T ⟨hT.le, le_rfl⟩ 0).2]
      simp only [hconst _ (_ + _)]
    have : obs (ϑ.map (fun x => x + D T x)) = obs ϑ := by
      simp only [hDc]
      exact obs_add h _
    linarith
