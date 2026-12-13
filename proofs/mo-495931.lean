import OMAStatements.S_mo_495931
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_495931.main := by
  intro G _ _ _
  have key : ∀ (h : G ≃ₜ G), h 1 = 1 → h '' connectedComponent (1 : G) = connectedComponent (1 : G) := by
    intro h h1
    have h1' : h.symm 1 = 1 := by rw [h.symm_apply_eq, h1]
    apply Set.Subset.antisymm
    · have := h.continuous.image_connectedComponent_subset (1 : G)
      rwa [h1] at this
    · intro x hx
      refine ⟨h.symm x, ?_, h.apply_symm_apply x⟩
      have := h.symm.continuous.image_connectedComponent_subset (1 : G)
      rw [h1'] at this
      exact this ⟨x, hx, rfl⟩
  refine ⟨?_, isClosed_connectedComponent, ?_⟩
  · refine ⟨fun n hn g => ?_⟩
    have := key (Homeomorph.mulLeft g |>.trans (Homeomorph.mulRight g⁻¹)) (by simp)
    change g * n * g⁻¹ ∈ connectedComponent (1 : G)
    rw [← this]
    exact ⟨n, hn, by simp⟩
  · intro φ hφ hφs
    exact key ⟨φ.toEquiv, hφ, hφs⟩ (map_one φ)
