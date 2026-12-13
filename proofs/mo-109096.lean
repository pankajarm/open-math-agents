import OMAStatements.S_mo_109096
import Mathlib
-- Credit: @pankajarm

theorem x218_dist_le_iff {n : ℕ} (x p q : EuclideanSpace ℝ (Fin n)) :
    dist x p ≤ dist x q ↔ inner ℝ x (q - p) ≤ (‖q‖ ^ 2 - ‖p‖ ^ 2) / 2 := by
  rw [dist_eq_norm, dist_eq_norm]
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  rw [norm_sub_sq_real, norm_sub_sq_real, inner_sub_right, real_inner_comm p x,
    real_inner_comm q x]
  constructor <;> intro h <;> linarith

theorem OMA.solution : type_of% @OMA.S_mo_109096.main := by
  intro n S p _
  have hV : {x : EuclideanSpace ℝ (Fin n) | ∀ q ∈ S, dist x p ≤ dist x q} =
      ⋂ q ∈ S, {x | inner ℝ x (q - p) ≤ (‖q‖ ^ 2 - ‖p‖ ^ 2) / 2} := by
    ext x
    simp only [Set.mem_iInter, Set.mem_setOf_eq]
    exact forall₂_congr fun q _ => x218_dist_le_iff x p q
  show _ ∧ _ ∧ _
  refine ⟨hV, ?_, ?_⟩
  · rw [hV]
    refine isClosed_biInter fun q _ => ?_
    exact isClosed_le (continuous_id.inner continuous_const) continuous_const
  · rw [hV]
    refine convex_iInter₂ fun q _ => ?_
    exact convex_halfSpace_le (innerₛₗ ℝ (q - p) |>.comp (LinearMap.id) |> fun f => by
      simpa using (show IsLinearMap ℝ (fun x : EuclideanSpace ℝ (Fin n) => inner ℝ x (q - p)) from
        ⟨fun a b => inner_add_left a b _, fun c a => real_inner_smul_left a _ c⟩)) _
