import OMAStatements.S_mo_120859
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_120859.main := by
  intro G _ _ _
  have hinv : ContinuousInv C(Circle, G) := by
    refine ⟨?_⟩
    have := ContinuousMap.continuous_postcomp (X := Circle)
      (⟨fun x : G => x⁻¹, continuous_inv⟩ : C(G, G))
    convert this using 1
    funext f
    ext x
    rfl
  refine ⟨{ toContinuousMul := inferInstance, toContinuousInv := hinv }, ?_, ?_, ?_⟩
  · show Continuous fun γ : C(Circle, G) => γ 1
    exact continuous_eval_const 1
  · intro g
    exact ⟨ContinuousMap.const Circle g, rfl⟩
  · intro γ
    refine ⟨(γ 1, ⟨ContinuousMap.const Circle (γ 1)⁻¹ * γ, ?_⟩), ?_, ?_⟩
    · simp
    · ext x
      simp
    · rintro ⟨g, ω, hω⟩ h
      have hx : ∀ x, γ x = g * ω x := fun x => by
        rw [h]
        rfl
      have hg : g = γ 1 := by
        rw [hx 1, hω, mul_one]
      subst hg
      refine Prod.ext rfl (Subtype.ext ?_)
      ext x
      show ω x = (γ 1)⁻¹ * γ x
      rw [hx x]
      group
