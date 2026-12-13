import OMAStatements.S_mo_498663
import Mathlib
-- Credit: @pankajarm

theorem x5_part1 (E : Type) [Group E] (z₁ z₂ : E) (h1 : z₁ ∈ Subgroup.center E)
    (h2 : z₂ ∈ Subgroup.center E) (e₁ e₂ : E) :
    (z₁ * e₁) * (z₂ * e₂) * (z₁ * e₁)⁻¹ * (z₂ * e₂)⁻¹ = e₁ * e₂ * e₁⁻¹ * e₂⁻¹ := by
  rw [Subgroup.mem_center_iff] at h1 h2
  have a1 : ∀ g, z₁ * g * z₁⁻¹ = g := fun g => by rw [← h1 g]; group
  have a2 : ∀ g, z₂ * g * z₂⁻¹ = g := fun g => by rw [← h2 g]; group
  have s1 : (z₁ * e₁) * (z₂ * e₂) * (z₁ * e₁)⁻¹ * (z₂ * e₂)⁻¹ =
      ((z₁ * e₁) * z₂ * (z₁ * e₁)⁻¹) * (z₁ * (e₁ * e₂ * e₁⁻¹) * z₁⁻¹) * e₂⁻¹ * z₂⁻¹ := by group
  have s2 : (z₁ * e₁) * z₂ * (z₁ * e₁)⁻¹ = z₂ := by rw [h2 (z₁ * e₁)]; group
  rw [s1, s2, a1]
  have s3 : z₂ * (e₁ * e₂ * e₁⁻¹) * e₂⁻¹ * z₂⁻¹ = z₂ * (e₁ * e₂ * e₁⁻¹ * e₂⁻¹) * z₂⁻¹ := by group
  rw [s3, a2]

theorem x5_part2 (E : Type) [Group E] : ∃ f : (E ⧸ Subgroup.center E) → (E ⧸ Subgroup.center E) → E,
        ∀ e₁ e₂ : E,
          f (QuotientGroup.mk e₁) (QuotientGroup.mk e₂) =
            e₁ * e₂ * e₁⁻¹ * e₂⁻¹ := by
  refine ⟨fun a b => a.out * b.out * a.out⁻¹ * b.out⁻¹, fun e₁ e₂ => ?_⟩
  obtain ⟨z₁, hz₁⟩ := QuotientGroup.mk_out_eq_mul (Subgroup.center E) e₁
  obtain ⟨z₂, hz₂⟩ := QuotientGroup.mk_out_eq_mul (Subgroup.center E) e₂
  have c1 : e₁ * (z₁ : E) = z₁ * e₁ := ((Subgroup.mem_center_iff.mp z₁.2) e₁)
  have c2 : e₂ * (z₂ : E) = z₂ * e₂ := ((Subgroup.mem_center_iff.mp z₂.2) e₂)
  simp only []
  rw [hz₁, hz₂, c1, c2]
  exact x5_part1 E z₁ z₂ z₁.2 z₂.2 e₁ e₂

theorem OMA.solution : type_of% @OMA.S_mo_498663.main := fun E _ => ⟨fun z₁ z₂ h1 h2 => x5_part1 E z₁ z₂ h1 h2, x5_part2 E⟩
