import OMAStatements.S_mo_508331
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_508331.main := by
  intro H _ _ _ V hV
  have : CompleteSpace V := hV.completeSpace_coe
  refine ⟨fun u => V.orthogonalProjectionOnto u, ?_, ?_, ?_, ?_, ?_⟩
  · intro u v
    have := Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right (𝕜 := ℝ) v u
    rw [← this, Submodule.coe_inner]
  · intro Q hQ
    funext u
    have hP : ∀ v : V, @inner ℝ H _ (V.orthogonalProjectionOnto u : H) (v : H) = @inner ℝ H _ u (v : H) := by
      intro v
      have := Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right (𝕜 := ℝ) v u
      rw [← this, Submodule.coe_inner]
    apply Subtype.ext
    have h1 := hQ u (Q u - V.orthogonalProjectionOnto u)
    have h2 := hP (Q u - V.orthogonalProjectionOnto u)
    rw [Submodule.coe_sub] at h1 h2
    have h3 : @inner ℝ H _ ((Q u : H) - (V.orthogonalProjectionOnto u : H))
        ((Q u : H) - (V.orthogonalProjectionOnto u : H)) = 0 := by
      rw [inner_sub_left, h1, h2, sub_self]
    rw [inner_self_eq_zero, sub_eq_zero] at h3
    exact h3
  · intro u
    exact Submodule.orthogonalProjectionOnto_mem_subspace_eq_self _
  · intro u
    exact Submodule.norm_orthogonalProjectionOnto_apply_le V u
  · intro u w
    have h1 := Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right (𝕜 := ℝ) (V.orthogonalProjectionOnto w) u
    have h2 := Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left (𝕜 := ℝ) (V.orthogonalProjectionOnto u) w
    rw [Submodule.coe_inner] at h1 h2
    rw [← h2, h1]
