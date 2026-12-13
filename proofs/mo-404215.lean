import OMAStatements.S_mo_404215
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_404215

theorem x5_inn_normal (N : Type) [Group N] : (innSubgroup N).Normal := by
  constructor
  rintro _ ⟨a, rfl⟩ ψ
  refine ⟨ψ a, ?_⟩
  ext y
  simp [MulAut.conj_apply, MulAut.mul_apply]

theorem x5_conjOn_mul {G : Type} [Group G] (N : Subgroup G) [N.Normal] (g₁ g₂ : G)
    (h : g₁⁻¹ * g₂ ∈ N) :
    conjOn N g₂ = conjOn N g₁ * MulAut.conj (⟨g₁⁻¹ * g₂, h⟩ : N) := by
  ext y
  simp only [MulAut.mul_apply, MulAut.conj_apply]
  show g₂ * (y : G) * g₂⁻¹ = g₁ * ((g₁⁻¹ * g₂) * y * (g₁⁻¹ * g₂)⁻¹) * g₁⁻¹
  group

theorem x5_conjOn_sq {G : Type} [Group G] (N : Subgroup G) [N.Normal] (g : G)
    (h : g ^ 2 ∈ N) :
    conjOn N g ^ 2 = MulAut.conj (⟨g ^ 2, h⟩ : N) := by
  ext y
  simp only [pow_two, MulAut.mul_apply, MulAut.conj_apply]
  show g * (g * (y : G) * g⁻¹) * g⁻¹ = (g * g) * y * (g * g)⁻¹
  group

theorem x5_all : ∀ (G : Type) [Group G] (N : Subgroup G) [N.Normal],
      N.index = 2 →
      ∃ (_ : (innSubgroup N).Normal),
        ∀ g₁ g₂ : G, g₁ ∉ N → g₂ ∉ N →
          g₁ ^ 2 ∈ N ∧
          g₁⁻¹ * g₂ ∈ N ∧
          (QuotientGroup.mk (conjOn N g₁) : MulAut N ⧸ innSubgroup N) =
            QuotientGroup.mk (conjOn N g₂) ∧
          (QuotientGroup.mk (conjOn N g₁) : MulAut N ⧸ innSubgroup N) ^ 2 = 1 := by
  intro G _ N _ h2
  refine ⟨x5_inn_normal N, fun g₁ g₂ h₁ h₂ => ?_⟩
  have sq : g₁ ^ 2 ∈ N := by
    rw [pow_two, Subgroup.mul_mem_iff_of_index_two h2]
  have dv : g₁⁻¹ * g₂ ∈ N := by
    rw [Subgroup.mul_mem_iff_of_index_two h2, inv_mem_iff]
    exact iff_of_false h₁ h₂
  refine ⟨sq, dv, ?_, ?_⟩
  · rw [QuotientGroup.eq, x5_conjOn_mul N g₁ g₂ dv, inv_mul_cancel_left]
    exact ⟨_, rfl⟩
  · have := x5_inn_normal N
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, x5_conjOn_sq N g₁ sq]
    exact ⟨_, rfl⟩

theorem OMA.solution : type_of% @OMA.S_mo_404215.main := x5_all
