import OMAStatements.S_mo_466990
import Mathlib

open scoped InnerProductSpace ZeroAtInfty in
theorem OMA.solution : type_of% @OMA.S_mo_466990.main := by
  intro X H _ _ _ _ _ _ feature B hB hfeat test htest
  let testLin : H →ₗ[ℝ] C₀(X, ℝ) :=
    { toFun := test
      map_add' := fun a b => by
        ext x
        simp [htest, inner_add_right]
      map_smul' := fun c a => by
        ext x
        simp [htest, inner_smul_right] }
  have tbound : ∀ h, ‖testLin h‖ ≤ B * ‖h‖ := by
    intro h
    show ‖test h‖ ≤ B * ‖h‖
    rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
    refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun x => ?_
    show ‖test h x‖ ≤ B * ‖h‖
    rw [htest, Real.norm_eq_abs]
    calc |⟪feature x, h⟫_ℝ| ≤ ‖feature x‖ * ‖h‖ := abs_real_inner_le_norm _ _
      _ ≤ B * ‖h‖ := mul_le_mul_of_nonneg_right (hfeat x) (norm_nonneg _)
  let testL : H →L[ℝ] C₀(X, ℝ) := testLin.mkContinuous B tbound
  have testL_apply : ∀ h, testL h = test h := fun h => rfl
  have tnorm : ‖testL‖ ≤ B := ContinuousLinearMap.opNorm_le_bound _ hB tbound
  let meanLin : StrongDual ℝ C₀(X, ℝ) →ₗ[ℝ] H :=
    { toFun := fun μ => (InnerProductSpace.toDual ℝ H).symm (μ.comp testL)
      map_add' := fun a b => by
        rw [ContinuousLinearMap.add_comp, map_add]
      map_smul' := fun c a => by
        rw [ContinuousLinearMap.smul_comp, LinearIsometryEquiv.map_smulₛₗ]
        simp }
  have mbound : ∀ μ, ‖meanLin μ‖ ≤ B * ‖μ‖ := by
    intro μ
    show ‖(InnerProductSpace.toDual ℝ H).symm (μ.comp testL)‖ ≤ B * ‖μ‖
    rw [LinearIsometryEquiv.norm_map]
    calc ‖μ.comp testL‖ ≤ ‖μ‖ * ‖testL‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖μ‖ * B := mul_le_mul_of_nonneg_left tnorm (by positivity)
      _ = B * ‖μ‖ := mul_comm _ _
  have minner : ∀ μ h, ⟪meanLin μ, h⟫_ℝ = μ (test h) := by
    intro μ h
    show ⟪(InnerProductSpace.toDual ℝ H).symm (μ.comp testL), h⟫_ℝ = μ (test h)
    rw [InnerProductSpace.toDual_symm_apply]
    rfl
  have mcont : Continuous meanLin := AddMonoidHomClass.continuous_of_bound meanLin B mbound
  let mean : StrongDual ℝ C₀(X, ℝ) →L[ℝ] H := ⟨meanLin, mcont⟩
  refine ⟨mean, ?_, ?_, ?_⟩
  · intro μ h
    exact minner μ h
  · intro μ
    exact (mbound μ).trans (le_of_eq (mul_comm _ _))
  apply WeakBilin.continuous_of_continuous_eval
  intro ℓ
  have e : ∀ μ : WeakDual ℝ C₀(X, ℝ),
      (topDualPairing ℝ H).flip (toWeakSpace ℝ H (mean μ.toStrongDual)) ℓ
        = μ (test ((InnerProductSpace.toDual ℝ H).symm ℓ)) := by
    intro μ
    have h1 := InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := H)
      (x := meanLin μ.toStrongDual) (y := ℓ)
    rw [real_inner_comm, minner] at h1
    exact h1.symm
  simp_rw [e]
  exact WeakDual.eval_continuous _
