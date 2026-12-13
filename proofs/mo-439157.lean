import OMAStatements.S_mo_439157
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_439157.main := by
  refine ⟨fun F _ I hI => (Ideal.eq_bot_or_top I).resolve_left hI, ?_⟩
  intro H E₂₀ E₀₁ E₁₁ E₀₂ _ _ _ _ _ F₁ F₂ hle d₂ e₀₂ e₁₁ e₂₀ h01 h11 h02
  have hq1 : Subsingleton (H ⧸ F₁) := e₀₂.toEquiv.injective.subsingleton
  have hq2 : Subsingleton (F₁ ⧸ F₂.comap F₁.subtype) := e₁₁.toEquiv.injective.subsingleton
  rw [Submodule.Quotient.subsingleton_iff] at hq1 hq2
  have hF2 : F₂ = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x ∈ F₁ := by rw [hq1]; exact Submodule.mem_top
    have : (⟨x, hx⟩ : F₁) ∈ F₂.comap F₁.subtype := by rw [hq2]; exact Submodule.mem_top
    exact this
  have hd : d₂ = 0 := by
    ext x
    rw [Subsingleton.elim x 0]
    simp
  have h1 : Function.Bijective (Submodule.mkQ (LinearMap.range d₂)) := by
    refine ⟨?_, Submodule.mkQ_surjective _⟩
    rw [← LinearMap.ker_eq_bot, Submodule.ker_mkQ, hd, LinearMap.range_zero]
  have h3 : Function.Bijective F₂.subtype :=
    ⟨Subtype.val_injective, fun h => ⟨⟨h, hF2 ▸ Submodule.mem_top⟩, rfl⟩⟩
  rw [LinearMap.coe_comp, LinearMap.coe_comp]
  exact h3.comp (e₂₀.bijective.comp h1)
