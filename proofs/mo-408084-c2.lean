import OMAStatements.S_mo_408084_c2
import Mathlib

namespace Y3_408084
open MeasureTheory OMA.S_mo_408084_c2

variable {m : ℕ}

lemma det_smooth : ContDiff ℝ 1 (fun A : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) => A.det) := by
  let b := (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
  have h : (fun A : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) => A.det)
      = fun A => ∑ σ : Equiv.Perm (Fin m), ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, (A (b i)) (σ i) := by
    ext A
    change LinearMap.det (A : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) = _
    rw [← LinearMap.det_toMatrix b, Matrix.det_apply']
    simp [LinearMap.toMatrix_apply, b]
  rw [h]
  refine ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_prod fun i _ => ?_)
  let ev : (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ :=
    (EuclideanSpace.proj (σ i)).comp (ContinuousLinearMap.apply ℝ _ (b i))
  exact ev.contDiff

lemma det_bound : ∃ K : ℝ, 0 ≤ K ∧ ∀ A : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m), ‖A‖ ≤ 1 →
    |(ContinuousLinearMap.id ℝ _ + A).det - 1| ≤ K * ‖A‖ := by
  have hF : ContDiff ℝ 1 (fun A : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) =>
      (ContinuousLinearMap.id ℝ _ + A).det) := det_smooth.comp (contDiff_const.add contDiff_id)
  haveI : ProperSpace (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)) := FiniteDimensional.proper_real _
  obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)) 1).exists_bound_of_continuousOn
    (hF.continuous_fderiv (by norm_num)).continuousOn
  have h0 : (0 : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)) ∈ Metric.closedBall 0 1 := by simp
  refine ⟨K, (norm_nonneg _).trans (hK 0 h0), fun A hA => ?_⟩
  have := (convex_closedBall (0 : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)) 1).norm_image_sub_le_of_norm_fderiv_le
    (fun x _ => (hF.differentiable (by norm_num)).differentiableAt) hK h0 (by simpa using hA : A ∈ _)
  have e : (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m))).det = 1 := LinearMap.det_id
  simpa [e] using this

lemma bij (V : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) (L : ℝ) (hV : ContDiff ℝ 1 V)
    (hL : ∀ x, ‖fderiv ℝ V x‖ ≤ L) (ε : ℝ) (hε : 0 < ε) (h1 : ε * L < 1) : Function.Bijective (step V ε) := by
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0)
  have hA : ApproximatesLinearOn (step V ε)
      ((ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m)) :
        EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)) Set.univ ⟨ε * L, by positivity⟩ := by
    intro x _ y _
    have h := convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (fun z _ => (hV.differentiable (by norm_num)).differentiableAt) (fun z _ => hL z) (Set.mem_univ y) (Set.mem_univ x)
    have e : step V ε x - step V ε y - (x - y) = ε • (V x - V y) := by
      unfold step; rw [smul_sub]; abel
    change ‖step V ε x - step V ε y - (x - y)‖ ≤ ε * L * ‖x - y‖
    rw [e, norm_smul, Real.norm_of_nonneg hε.le, mul_assoc]
    exact mul_le_mul_of_nonneg_left h hε.le
  have hc : Subsingleton (EuclideanSpace ℝ (Fin m)) ∨ (⟨ε * L, by positivity⟩ : NNReal) <
      ‖((ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin m))).symm :
        EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))‖₊⁻¹ := by
    rcases subsingleton_or_nontrivial (EuclideanSpace ℝ (Fin m)) with h | h
    · exact Or.inl h
    · right
      have : ‖((ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin m))).symm :
        EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))‖₊ = 1 := by
        have h' : ((ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin m))).symm :
          EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)) = ContinuousLinearMap.id ℝ _ := rfl
        rw [h']; ext; simp
      rw [this, inv_one]
      exact h1
  exact ⟨Set.injOn_univ.1 (hA.injOn hc), hA.surjective hc⟩

end Y3_408084

theorem OMA.solution : type_of% @OMA.S_mo_408084_c2.main := by
  intro m V L hV hL
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0)
  obtain ⟨K, hK0, hK⟩ := Y3_408084.det_bound (m := m)
  refine ⟨K * L, fun ε hε h1 => ?_⟩
  have hb := Y3_408084.bij V L hV hL ε hε h1
  have hd : ∀ x, HasFDerivAt (OMA.S_mo_408084_c2.step V ε) (ContinuousLinearMap.id ℝ _ + ε • fderiv ℝ V x) x := fun x =>
    (hasFDerivAt_id x).add (((hV.differentiable (by norm_num)) x).hasFDerivAt.const_smul ε)
  refine ⟨hb, fun x => ?_, fun g => ?_⟩
  · rw [(hd x).fderiv]
    have hn : ‖ε • fderiv ℝ V x‖ ≤ ε * L := by
      rw [norm_smul, Real.norm_of_nonneg hε.le]; exact mul_le_mul_of_nonneg_left (hL x) hε.le
    calc _ ≤ K * ‖ε • fderiv ℝ V x‖ := hK _ (by linarith)
      _ ≤ K * (ε * L) := mul_le_mul_of_nonneg_left hn hK0
      _ = K * L * ε := by ring
  · have := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul MeasureTheory.volume MeasurableSet.univ
      (fun x _ => ((hd x).differentiableAt.hasFDerivAt).hasFDerivWithinAt) hb.1.injOn g
    rw [Set.image_univ, hb.2.range_eq] at this
    simpa using this
