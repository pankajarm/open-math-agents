import OMAStatements.S_mo_327592
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_327592.main := by
  intro R N M₁ M₂ _ _ _ _ _ _ _ _ _ i₁ i₂ h₁ h₂
  set P : Submodule R (M₁ × M₂) → Prop := fun L =>
    LinearMap.range (i₁.prod i₂) ≤ L ∧
    L ⊓ Submodule.prod ⊤ ⊥ = ⊥ ∧
    L ⊓ Submodule.prod ⊥ ⊤ = ⊥ with hP
  have h0 : P (LinearMap.range (i₁.prod i₂)) := by
    refine ⟨le_rfl, ?_, ?_⟩
    · rw [Submodule.eq_bot_iff]
      rintro x ⟨⟨n, rfl⟩, hx⟩
      have hx2 : i₂ n = 0 := (Submodule.mem_prod.1 hx).2
      have : n = 0 := h₂ (by rw [hx2, map_zero])
      simp [this]
    · rw [Submodule.eq_bot_iff]
      rintro x ⟨⟨n, rfl⟩, hx⟩
      have hx1 : i₁ n = 0 := (Submodule.mem_prod.1 hx).1
      have : n = 0 := h₁ (by rw [hx1, map_zero])
      simp [this]
  obtain ⟨K, hK, hmax⟩ := (set_has_maximal_iff_noetherian (R := R) (M := M₁ × M₂)).2 inferInstance
    {L | P L} ⟨_, h0⟩
  refine ⟨K, hK, fun L hL hKL => ?_⟩
  by_contra hne
  exact hmax L hL (lt_of_le_of_ne hKL (fun h => hne (h ▸ le_rfl)))
