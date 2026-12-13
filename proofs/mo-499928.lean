import OMAStatements.S_mo_499928
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_499928

theorem rayMonoOMA {V : Type} [AddCommGroup V] [Module ℝ V]
    (a b : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (ha : ∀ v : V, 0 ≤ a v v) (hb : ∀ v : V, v ≠ 0 → 0 < b v v)
    (S₁ S₂ : Submodule ℝ V) (h : S₁ ≤ S₂) (hne : ∃ v ∈ S₁, v ≠ 0) :
    rayleighInf a b S₂ ≤ rayleighInf a b S₁ := by
  unfold rayleighInf
  obtain ⟨v, hv, hv0⟩ := hne
  apply csInf_le_csInf
  · refine ⟨0, ?_⟩
    rintro _ ⟨w, -, hw0, rfl⟩
    exact div_nonneg (ha w) (hb w hw0).le
  · exact ⟨_, v, hv, hv0, rfl⟩
  · rintro _ ⟨w, hw, hw0, rfl⟩
    exact ⟨w, h hw, hw0, rfl⟩

theorem OMA.solution : type_of% @OMA.S_mo_499928.main := by
  intro V _ _ a b ha hb
  refine ⟨fun S hne => rayMonoOMA a b ha hb S ⊤ le_top hne,
    fun S₁ S₂ h hne => rayMonoOMA a b ha hb S₁ S₂ h hne, ?_⟩
  intro S u μ hu hu0 hμ
  unfold rayleighInf
  have hbu := hb u hu0
  have hq : a u u / b u u = μ := by
    rw [hμ u hu, mul_div_assoc, div_self hbu.ne', mul_one]
  rw [← hq]
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro _ ⟨w, -, hw0, rfl⟩
    exact div_nonneg (ha w) (hb w hw0).le
  · exact ⟨u, hu, hu0, rfl⟩
