import OMAStatements.S_mo_286972
import Mathlib
-- Credit: @pankajarm

open scoped InnerProductSpace

open OMA.S_mo_286972 in
theorem OMA.solution : type_of% @OMA.S_mo_286972.main := by
  intro U H _ _ _ _ _ _ n Φ ΔM ΔN
  have h3 : (∑ k : Fin n, |⟪Φ k (ΔM k), ΔN k⟫_ℝ|) ^ 2 ≤
      quadVar (fun k => Φ k (ΔM k)) * quadVar ΔN := by
    calc (∑ k : Fin n, |⟪Φ k (ΔM k), ΔN k⟫_ℝ|) ^ 2
        ≤ (∑ k : Fin n, ‖Φ k (ΔM k)‖ * ‖ΔN k‖) ^ 2 := by
          apply pow_le_pow_left₀ (Finset.sum_nonneg fun k _ => abs_nonneg _)
          exact Finset.sum_le_sum fun k _ => abs_real_inner_le_norm _ _
      _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  refine ⟨?_, ?_, h3, ?_⟩
  · unfold quadCovar
    exact Finset.sum_congr rfl fun k _ => (ContinuousLinearMap.adjoint_inner_right _ _ _).symm
  · intro h₁ h₂
    exact Finset.sum_congr rfl fun k _ => by rw [ContinuousLinearMap.adjoint_inner_right]
  · refine le_trans ?_ h3
    apply pow_le_pow_left₀ (abs_nonneg _)
    unfold quadCovar
    exact Finset.abs_sum_le_sum_abs _ _
