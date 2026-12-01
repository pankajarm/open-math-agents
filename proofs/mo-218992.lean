import OMAStatements.S_mo_218992
import Mathlib

namespace OMA.W263C

open Filter Metric
open scoped ENNReal Topology

section
variable {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

noncomputable def mkT (hpr : 0 < p.toReal) (f : ℕ → X →L[𝕜] 𝕜) (C : ℝ) (hC0 : 0 ≤ C)
    (hC : ∀ (x : X) (s : Finset ℕ), ∑ i ∈ s, ‖f i x‖ ^ p.toReal ≤ (C * ‖x‖) ^ p.toReal) :
    X →L[𝕜] lp (fun _ : ℕ => 𝕜) p :=
  LinearMap.mkContinuous
    { toFun := fun x => ⟨fun i => f i x, memℓp_gen' (hC x)⟩
      map_add' := fun x y => by
        ext i
        show f i (x + y) = f i x + f i y
        exact map_add _ _ _
      map_smul' := fun c x => by
        ext i
        show f i (c • x) = c • f i x
        exact map_smul _ _ _ }
    C (fun x => lp.norm_le_of_forall_sum_le hpr (mul_nonneg hC0 (norm_nonneg x)) (hC x))

lemma mkT_apply (hpr : 0 < p.toReal) (f : ℕ → X →L[𝕜] 𝕜) (C : ℝ) (hC0 : 0 ≤ C)
    (hC : ∀ (x : X) (s : Finset ℕ), ∑ i ∈ s, ‖f i x‖ ^ p.toReal ≤ (C * ‖x‖) ^ p.toReal)
    (x : X) (i : ℕ) : (mkT hpr f C hC0 hC x) i = f i x := rfl

lemma dir1 (hpr : 0 < p.toReal)
    (hcomp : ∀ T : X →L[𝕜] lp (fun _ : ℕ => 𝕜) p, IsCompactOperator T)
    (f : ℕ → X →L[𝕜] 𝕜)
    (hf : ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : X) (s : Finset ℕ),
          ∑ i ∈ s, ‖f i x‖ ^ p.toReal ≤ (C * ‖x‖) ^ p.toReal) :
    TendstoUniformlyOn (fun N x => ∑ i ∈ Finset.range N, ‖f i x‖ ^ p.toReal)
      (fun x => ∑' i, ‖f i x‖ ^ p.toReal) atTop (Metric.closedBall 0 1) := by
  obtain ⟨C, hC0, hC⟩ := hf
  set T := mkT hpr f C hC0 hC with hTdef
  have hT : IsCompactOperator (T : X →ₗ[𝕜] lp (fun _ : ℕ => 𝕜) p) := hcomp T
  have hK := hT.isCompact_closure_image_closedBall 1
  set K := closure ((T : X →ₗ[𝕜] lp (fun _ : ℕ => 𝕜) p) '' Metric.closedBall 0 1)
  have hD : TendstoUniformlyOn
      (fun (N : ℕ) (z : lp (fun _ : ℕ => 𝕜) p) => ∑ i ∈ Finset.range N, ‖z i‖ ^ p.toReal)
      (fun z => ‖z‖ ^ p.toReal) atTop K := by
    apply Monotone.tendstoUniformlyOn_of_forall_tendsto hK
    · intro N
      apply Continuous.continuousOn
      apply continuous_finsetSum
      intro i _
      exact ((lp.evalCLM 𝕜 (fun _ : ℕ => 𝕜) p i).continuous.norm).rpow_const
        (fun _ => Or.inr hpr.le)
    · intro z _ a b hab
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hab)
        (fun i _ _ => Real.rpow_nonneg (norm_nonneg _) _)
    · exact (continuous_norm.rpow_const (fun _ => Or.inr hpr.le)).continuousOn
    · intro z _
      exact (lp.hasSum_norm hpr z).tendsto_sum_nat
  have h2 := (hD.comp T).mono (show Metric.closedBall (0 : X) 1 ⊆ T ⁻¹' K from
    fun x hx => subset_closure ⟨x, hx, rfl⟩)
  have e1 : (fun x => ∑' i, ‖f i x‖ ^ p.toReal) = (fun z => ‖z‖ ^ p.toReal) ∘ T := by
    funext x
    simp only [Function.comp_apply]
    rw [lp.norm_rpow_eq_tsum hpr]
    rfl
  rw [e1]
  exact h2

lemma dir2 (hpr : 0 < p.toReal)
    (hunif : ∀ f : ℕ → X →L[𝕜] 𝕜,
      (∃ C : ℝ, 0 ≤ C ∧ ∀ (x : X) (s : Finset ℕ),
          ∑ i ∈ s, ‖f i x‖ ^ p.toReal ≤ (C * ‖x‖) ^ p.toReal) →
      TendstoUniformlyOn (fun N x => ∑ i ∈ Finset.range N, ‖f i x‖ ^ p.toReal)
        (fun x => ∑' i, ‖f i x‖ ^ p.toReal) atTop (Metric.closedBall 0 1))
    (T : X →L[𝕜] lp (fun _ : ℕ => 𝕜) p) : IsCompactOperator T := by
  set f : ℕ → X →L[𝕜] 𝕜 := fun i => (lp.evalCLM 𝕜 (fun _ : ℕ => 𝕜) p i).comp T with hfdef
  have hfx : ∀ i x, f i x = T x i := fun _ _ => rfl
  have hU := hunif f ⟨‖T‖, norm_nonneg _, fun x s => by
    simp only [hfx]
    exact (lp.sum_rpow_le_norm_rpow hpr (T x) s).trans
      (Real.rpow_le_rpow (norm_nonneg _) (T.le_opNorm x) hpr.le)⟩
  set TN : ℕ → X →L[𝕜] lp (fun _ : ℕ => 𝕜) p := fun N =>
    ∑ i ∈ Finset.range N, (lp.singleContinuousLinearMap 𝕜 (fun _ : ℕ => 𝕜) p i).comp (f i)
    with hTN
  have hk : ∀ i, IsCompactOperator
      ((lp.singleContinuousLinearMap 𝕜 (fun _ : ℕ => 𝕜) p i).comp (f i)) := by
    intro i
    exact (isCompactOperator_of_locallyCompactSpace_rng
      (lp.singleContinuousLinearMap 𝕜 (fun _ : ℕ => 𝕜) p i)).comp_clm (f i)
  have hTNc : ∀ N, IsCompactOperator (TN N) := by
    intro N
    induction N with
    | zero =>
      show IsCompactOperator (⇑(∑ i ∈ Finset.range 0,
        (lp.singleContinuousLinearMap 𝕜 (fun _ : ℕ => 𝕜) p i).comp (f i)))
      rw [Finset.sum_range_zero, ContinuousLinearMap.coe_zero']
      exact isCompactOperator_zero
    | succ N ih =>
      show IsCompactOperator (⇑(∑ i ∈ Finset.range (N + 1),
        (lp.singleContinuousLinearMap 𝕜 (fun _ : ℕ => 𝕜) p i).comp (f i)))
      rw [Finset.sum_range_succ, ContinuousLinearMap.coe_add']
      exact ih.add (hk N)
  have hTNx : ∀ N x, TN N x = ∑ i ∈ Finset.range N, lp.single p i (T x i) := by
    intro N x
    simp only [hTN, ContinuousLinearMap.sum_apply, ContinuousLinearMap.comp_apply,
      lp.singleContinuousLinearMap_apply, hfx]
  have hlim : Tendsto TN atTop (𝓝 T) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hδ : 0 < (ε / 2) ^ p.toReal := Real.rpow_pos_of_pos (by linarith) _
    obtain ⟨N, hN⟩ := eventually_atTop.1 (Metric.tendstoUniformlyOn_iff.1 hU _ hδ)
    refine ⟨N, fun n hn => ?_⟩
    rw [dist_eq_norm]
    refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_of_unit_norm (C := ε / 2) (by linarith)
      (fun x hx => ?_)) (by linarith)
    have hxb : x ∈ Metric.closedBall (0 : X) 1 := by simp [hx]
    have h1 := hN n hn x hxb
    rw [ContinuousLinearMap.sub_apply, norm_sub_rev, hTNx]
    have h2 := lp.norm_compl_sum_single hpr (T x) (Finset.range n)
    rw [lp.norm_rpow_eq_tsum hpr (T x)] at h2
    have h3 : ‖T x - ∑ i ∈ Finset.range n, lp.single p i (T x i)‖ ^ p.toReal
        < (ε / 2) ^ p.toReal := by
      rw [h2]
      rw [Real.dist_eq] at h1
      simp only [hfx] at h1
      exact lt_of_le_of_lt (le_abs_self _) h1
    exact ((Real.rpow_le_rpow_iff (norm_nonneg _) (by linarith) hpr).1 h3.le)
  exact isCompactOperator_of_tendsto hlim (Eventually.of_forall hTNc)

end

end OMA.W263C

open OMA.W263C in
theorem OMA.solution : type_of% @OMA.S_mo_218992.main := by
  intro 𝕜 _ X _ _ _ p hp hpt
  have hpr : 0 < p.toReal := ENNReal.toReal_pos (by
    intro h; rw [h] at hp; exact absurd hp (by simp)) hpt
  let _ : Fact (1 ≤ p) := ⟨hp.le⟩
  exact ⟨fun h f hf => dir1 hpr h f hf, fun h T => dir2 hpr h T⟩
