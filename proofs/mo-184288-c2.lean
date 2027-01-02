import OMAStatements.S_mo_184288_c2
import Mathlib.Tactic.Linarith

open scoped NNReal

private lemma finiteTests {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {K : Set X} (hK : IsCompact K) {c : ℝ} (hc : 0 < c) :
    ∃ s : Finset (X →L[ℝ] ℝ), ∀ x ∈ K, 2*c ≤ ‖x‖ → ∃ f ∈ s, c ≤ ‖f x‖ := by
  let U := fun f : X →L[ℝ] ℝ => {x | ‖x‖ < 2*c} ∪ {x | c < ‖f x‖}
  have ho : ∀ f, IsOpen (U f) := fun f =>
    (isOpen_lt continuous_norm continuous_const).union
      (isOpen_lt continuous_const f.continuous.norm)
  have hu : K ⊆ ⋃ f, U f := by
    intro x _
    obtain ⟨f, _, hf⟩ := exists_dual_vector'' ℝ x
    refine Set.mem_iUnion.mpr ⟨f, ?_⟩
    rcases lt_or_ge ‖x‖ (2*c) with h|h
    · exact Or.inl h
    · right
      change c < ‖f x‖
      change f x = ‖x‖ at hf
      rw [hf, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      linarith
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover U ho hu
  refine ⟨s, fun x hx hx' => ?_⟩
  obtain ⟨f, hf, h⟩ := Set.mem_iUnion₂.mp (hs hx)
  exact ⟨f, hf, le_of_lt (h.resolve_left (not_lt.mpr hx'))⟩

set_option maxHeartbeats 1200000 in
theorem OMA.solution : type_of% @OMA.S_mo_184288_c2.main := by
  classical
  intro E H X _ _ _ _ _ _ _ _ _ j c hc hj hK
  let B := (ContinuousLinearMap.snd ℝ H X).comp j
  obtain ⟨K, hcomp, hcover⟩ :=
    IsCompactOperator.image_closedBall_subset_compact (f := B.toLinearMap) hK 1
  obtain ⟨s, hs⟩ := finiteTests hcomp hc
  let D : X →L[ℝ] (s → ℝ) := ContinuousLinearMap.pi fun i : s => i.val
  let Q : X →L[ℝ] EuclideanSpace ℝ s :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : s => ℝ)).symm.toContinuousLinearMap.comp D
  let W := WithLp 2 (H × EuclideanSpace ℝ s)
  let T : H × X →L[ℝ] W :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ H (EuclideanSpace ℝ s)).symm.toContinuousLinearMap.comp
      ((ContinuousLinearMap.id ℝ H).prodMap Q)
  let A := T.comp j
  have hA : AntilipschitzWith (⟨c⁻¹, inv_nonneg.mpr hc.le⟩ : ℝ≥0) A := by
    refine antilipschitz_of_bound_of_norm_one (𝕜 := ℝ) A ?_
    intro z hz
    change 1 ≤ c⁻¹ * ‖A z‖
    rw [le_inv_mul_iff₀ hc, mul_one]
    have hmax := hj z hz
    rw [Prod.norm_def] at hmax
    rcases le_max_iff.mp hmax with h|h
    · have hfst : ‖(j z).1‖ ≤ ‖A z‖ := WithLp.norm_fst_le H (A z)
      linarith
    · have hm : (j z).2 ∈ K :=
        hcover ⟨z, by simp [Metric.mem_closedBall, hz], rfl⟩
      obtain ⟨f, hf, hf'⟩ := hs _ hm h
      have hcoord : ‖f (j z).2‖ ≤ ‖Q (j z).2‖ :=
        PiLp.norm_apply_le (Q (j z).2) ⟨f, hf⟩
      exact hf'.trans (hcoord.trans (WithLp.norm_snd_le H (A z)))
  have hclosed := hA.isClosed_range A.uniformContinuous
  have : CompleteSpace A.range :=
    (show IsClosed (A.range : Set W) from hclosed).completeSpace_coe
  have hleft : A.HasLeftInverse :=
    .of_injective_of_isClosed_range_of_closedComplement_range hA.injective hclosed
      A.range.isTopCompl_orthogonal.closedComplemented
  obtain ⟨P, hP⟩ := hleft
  let L := P.comp T
  have hl : ∀ z, L (j z) = z := hP
  refine ⟨(show j.HasLeftInverse from ⟨L, hl⟩).closedComplemented_range, L, s, hl, ?_⟩
  intro h x y hxy
  have hD : D x = D y := funext fun i => hxy i i.property
  have hQ : Q x = Q y := by simp only [Q, ContinuousLinearMap.comp_apply, hD]
  have hT : T (h,x) = T (h,y) := by
    change WithLp.toLp 2 (h, Q x) = WithLp.toLp 2 (h, Q y)
    rw [hQ]
  exact congrArg P hT
