import OMAStatements.S_mo_427128
import Mathlib
-- Credit: @pankajarm

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_427128.main := by
  intro C _ X I₁ I₂ f₁ f₂ h₁ h₂ hI₁ hI₂
  obtain ⟨hm₁, he₁⟩ := h₁
  obtain ⟨hm₂, he₂⟩ := h₂
  let g : I₁ ⟶ I₂ := Injective.factorThru f₂ f₁
  have hg : f₁ ≫ g = f₂ := Injective.comp_factorThru f₂ f₁
  have gm : Mono g := he₁ g (by rw [hg]; exact hm₂)
  let r : I₂ ⟶ I₁ := Injective.factorThru (𝟙 I₁) g
  have hr : g ≫ r = 𝟙 I₁ := Injective.comp_factorThru (𝟙 I₁) g
  have rm : Mono r := he₂ r (by
    have : f₂ ≫ r = f₁ := by rw [← hg, Category.assoc, hr, Category.comp_id]
    rw [this]; exact hm₁)
  have : IsSplitEpi r := ⟨⟨g, hr⟩⟩
  have : IsIso r := isIso_of_mono_of_isSplitEpi r
  have hgi : g = inv r := by
    rw [← Category.comp_id g, ← IsIso.hom_inv_id r, ← Category.assoc, hr, Category.id_comp]
  have : IsIso g := by rw [hgi]; infer_instance
  exact ⟨asIso g, hg⟩
