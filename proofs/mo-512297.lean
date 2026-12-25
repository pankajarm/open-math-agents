import OMAStatements.S_mo_512297
import Mathlib
namespace OMA_H_O
open OMA.S_mo_512297 OMA.S_mo_512297.PolygonPair Set Metric Filter
open scoped OnePoint Topology

lemma approx (g : ℂ → ℂ) (hc : ContinuousOn g (closedBall 0 1)) (hd : DifferentiableOn ℂ g (ball 0 1))
    (ε : ℝ) (hε : 0 < ε) : ∃ N : ℕ, ∀ n ≥ N, ∃ c : ℕ → ℂ, ∀ w ∈ closedBall (0:ℂ) 1,
      ‖g w - ∑ i ∈ Finset.range n, c i * w ^ i‖ < ε := by
  have hu := (isCompact_closedBall (0:ℂ) 1).uniformContinuousOn_of_continuous hc
  obtain ⟨δ, hδ, H⟩ := Metric.uniformContinuousOn_iff.1 hu (ε/2) (by positivity)
  obtain ⟨r, hr0, hr1, hrd⟩ : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ 1 - r < δ := by
    refine ⟨1 - min δ 1 / 2, ?_, ?_, ?_⟩
    · linarith [min_le_right δ 1]
    · linarith [lt_min hδ one_pos]
    · linarith [min_le_left δ 1, lt_min hδ one_pos]
  obtain ⟨R, hR1, hR2⟩ := exists_between ((one_lt_inv₀ hr0).2 hr1)
  obtain ⟨S, hS1, hS2⟩ := exists_between hR1
  lift R to NNReal using by linarith
  lift S to NNReal using by linarith
  have hdh : DifferentiableOn ℂ (fun w => g (r * w)) (closedBall 0 R) := by
    refine hd.comp (by fun_prop) ?_
    intro w hw
    simp only [mem_closedBall, mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0] at hw ⊢
    calc r * ‖w‖ ≤ r * R := by gcongr
      _ < r * r⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ hr0.ne'
  have hp := hdh.hasFPowerSeriesOnBall (by exact_mod_cast (by linarith : (0:ℝ) < R))
  have ht := hp.tendstoUniformlyOn (r' := S) (by exact_mod_cast hS2)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (Metric.tendstoUniformlyOn_iff.1 ht (ε/2) (by positivity))
  refine ⟨N, fun n hn => ⟨fun i => (cauchyPowerSeries (fun w => g (r * w)) 0 R).coeff i, fun w hw => ?_⟩⟩
  have hw' : ‖w‖ ≤ 1 := by simpa using hw
  have h1 := hN n hn w (by simp only [mem_ball, dist_zero_right]; linarith)
  have h2 := H w hw (r * w) (by
      simp only [mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
      nlinarith [norm_nonneg w]) (by
      rw [dist_eq_norm, show w - r * w = ((1 - r : ℝ) : ℂ) * w by push_cast; ring, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
      nlinarith [norm_nonneg w])
  have h3 : (cauchyPowerSeries (fun w => g (r * w)) 0 R).partialSum n w = ∑ i ∈ Finset.range n, (cauchyPowerSeries (fun w => g (r * w)) 0 R).coeff i * w ^ i := by
    unfold FormalMultilinearSeries.partialSum
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff, smul_eq_mul, mul_comm]
  rw [h3, zero_add] at h1
  rw [← dist_eq_norm]
  linarith [dist_triangle (g w) (g (r * w)) (∑ i ∈ Finset.range n, (cauchyPowerSeries (fun w => g (r * w)) 0 R).coeff i * w ^ i)]

lemma grid_dense : DenseRange grid :=
  Complex.equivRealProdCLM.symm.surjective.denseRange.comp
    (Rat.denseRange_cast.prodMap Rat.denseRange_cast) Complex.equivRealProdCLM.symm.continuous

lemma ev (D : Set Sphere) (s : SC) (u : Sphere → ℂ) (h : chart D s u) : evaluable D s u := by
  obtain ⟨hr, h1, h2, h3, h4⟩ := h
  refine ⟨fun hi => ?_, fun x hx => ⟨fun δ hδ => ?_, fun k ε hε => ?_⟩⟩
  · by_contra h0
    have := (h1 _ hi).2
    unfold SC.point at this
    rw [if_neg (fun h => h0 h.2)] at this
    exact OnePoint.coe_ne_infty _ this
  · obtain ⟨a, b⟩ := h1 _ hx
    have hV : ((↑) '' ball x δ : Set Sphere) ∈ 𝓝 (s.point (u x)) := by
      rw [b]
      exact (OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball).mem_nhds ⟨x, mem_ball_self hδ, rfl⟩
    obtain ⟨O, hO, hO1, hO2⟩ := mem_nhdsWithin.1 (h3 _ a hV)
    have hcl : u x ∈ closure (ball (0:ℂ) 1) := by rwa [closure_ball _ one_ne_zero]
    obtain ⟨z, hz⟩ := mem_closure_iff.1 hcl O hO hO1
    obtain ⟨q, hq⟩ := grid_dense.exists_mem_open (hO.inter isOpen_ball) ⟨z, hz⟩
    obtain ⟨y, hy, hy'⟩ := hO2 ⟨hq.1, ball_subset_closedBall hq.2⟩
    exact ⟨q, hq.2, y, hy'.symm, by rw [dist_comm]; exact hy⟩
  · have hc := (hr.1.pow k) _ hx
    obtain ⟨O, hO, hO1, hO2⟩ := mem_nhdsWithin.1 (hc (ball_mem_nhds _ hε))
    obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 (hO.preimage OnePoint.continuous_coe) x hO1
    refine ⟨δ, hδ, fun q hq y hy hxy => ?_⟩
    obtain ⟨a, b⟩ := h2 _ (ball_subset_closedBall hq)
    rw [hy] at a b
    have := hO2 ⟨hb (by rw [mem_ball, dist_comm]; exact hxy), a⟩
    rw [← b]
    exact this

lemma reg_pow {D : Set Sphere} {u : Sphere → ℂ} (h : regular D u) (k : ℕ) : regular D (fun x => u x ^ k) :=
  ⟨h.1.pow k, fun z hz => (h.2.1 z hz).pow k, fun hz => (h.2.2 hz).pow k⟩
lemma reg_zero (D : Set Sphere) : regular D 0 :=
  ⟨continuousOn_const, fun _ _ => differentiableAt_const _, fun _ => differentiableAt_const _⟩
lemma reg_add {D : Set Sphere} {u v : Sphere → ℂ} (h : regular D u) (h' : regular D v) : regular D (u + v) :=
  ⟨h.1.add h'.1, fun z hz => (h.2.1 z hz).add (h'.2.1 z hz), fun hz => (h.2.2 hz).add (h'.2.2 hz)⟩
lemma reg_smul {D : Set Sphere} {u : Sphere → ℂ} (c : ℂ) (h : regular D u) : regular D (c • u) :=
  ⟨h.1.const_smul c, fun z hz => (h.2.1 z hz).const_smul c, fun hz => (h.2.2 hz).const_smul c⟩

lemma side (D : Set Sphere) (s : SC) (u f : Sphere → ℂ) (h : chart D s u) (hf : regular D f) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ c : ℕ → ℂ, ∀ x ∈ closure D, ‖f x - ∑ i ∈ Finset.range n, c i * u x ^ i‖ < ε := by
  obtain ⟨hr, h1, h2, h3, h4⟩ := h
  obtain ⟨N, hN⟩ := approx (fun w => f (s.point w)) (hf.1.comp h3 (fun w hw => (h2 w hw).1)) (by
    intro w hw
    apply DifferentiableAt.differentiableWithinAt
    obtain ⟨hD, v, hv, he | ⟨h0, he⟩⟩ := h4 w hw
    · have e := he.eq_of_nhds
      rw [e] at hD
      exact ((hf.2.1 _ hD).comp w hv).congr_of_eventuallyEq (he.fun_comp f)
    · have e := he.eq_of_nhds
      simp only [h0, reciprocalChart, if_true] at e
      rw [e] at hD
      have hg := hf.2.2 hD
      rw [← h0] at hg
      exact (hg.comp w hv).congr_of_eventuallyEq (he.fun_comp f)) ε hε
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨c, hc⟩ := hN n hn
  refine ⟨c, fun x hx => ?_⟩
  have := hc (u x) (h1 x hx).1
  simpa only [(h1 x hx).2] using this
end OMA_H_O
open OMA.S_mo_512297 OMA.S_mo_512297.PolygonPair OMA_H_O in
theorem OMA.solution : type_of% @OMA.S_mo_512297.main := by
  intro U hU s t hs ht
  refine ⟨fun w hw k => ⟨?_, ?_⟩, ev _ _ _ hs, ev _ _ _ ht, ?_, fun n => ⟨?_, ?_⟩, ?_⟩
  · simp only [left]; rw [(hs.2.2.1 w hw).2]
  · simp only [right]; rw [(ht.2.2.1 w hw).2]
  · intro m n hmn
    exact Submodule.span_mono (Set.union_subset_union (Set.image_mono (Set.Iio_subset_Iio hmn)) (Set.image_mono (Set.Iio_subset_Iio hmn)))
  · exact FiniteDimensional.span_of_finite ℂ (((Set.finite_Iio n).image _).union ((Set.finite_Iio n).image _))
  · intro q hq
    unfold trial at hq
    induction hq using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨k, _, rfl⟩ | ⟨k, _, rfl⟩
      · exact ⟨reg_pow hs.1 k, reg_zero _⟩
      · exact ⟨reg_zero _, reg_pow ht.1 k⟩
    | zero => exact ⟨reg_zero _, reg_zero _⟩
    | add x y _ _ hx hy => exact ⟨reg_add hx.1 hy.1, reg_add hx.2 hy.2⟩
    | smul c x _ hx => exact ⟨reg_smul c hx.1, reg_smul c hx.2⟩
  · intro p hp ε hε
    obtain ⟨N, hN⟩ := side _ _ _ _ hs hp.1 (ε/2) (by positivity)
    obtain ⟨M, hM⟩ := side _ _ _ _ ht hp.2 (ε/2) (by positivity)
    refine ⟨max N M, fun n hn => ?_⟩
    obtain ⟨c, hc⟩ := hN n (le_trans (le_max_left _ _) hn)
    obtain ⟨d, hd⟩ := hM n (le_trans (le_max_right _ _) hn)
    let q : Pair := ∑ i ∈ Finset.range n, (c i • left s.coord i + d i • right t.coord i)
    have q1 : ∀ x, q.1 x = ∑ i ∈ Finset.range n, c i * s.coord x ^ i := by
      intro x; simp [q, Prod.fst_sum, Finset.sum_apply, left, right]
    have q2 : ∀ x, q.2 x = ∑ i ∈ Finset.range n, d i * t.coord x ^ i := by
      intro x; simp [q, Prod.snd_sum, Finset.sum_apply, left, right]
    have a1 : ∀ x ∈ closure U, ‖p.1 x - q.1 x‖ < ε / 2 := fun x hx => by rw [q1]; exact hc x hx
    have a2 : ∀ x ∈ closure (Outside U), ‖p.2 x - q.2 x‖ < ε / 2 := fun x hx => by rw [q2]; exact hd x hx
    refine ⟨q, ?_, a1, a2, fun x hx => ?_⟩
    · refine Submodule.sum_mem _ fun i hi => Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ?_)) (Submodule.smul_mem _ _ (Submodule.subset_span ?_))
      · exact Or.inl ⟨i, by simpa using hi, rfl⟩
      · exact Or.inr ⟨i, by simpa using hi, rfl⟩
    · have e : jump p x - jump q x = (p.1 x - q.1 x) - (p.2 x - q.2 x) := by simp only [jump]; ring
      rw [e]
      linarith [norm_sub_le (p.1 x - q.1 x) (p.2 x - q.2 x), a1 x hx.1, a2 x hx.2]
