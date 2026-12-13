import OMAStatements.S_mo_306250
import Mathlib.Tactic

namespace OMA.W11_306250
open OMA.S_mo_306250

lemma conv_bi {G : Type} [Group G] [Fintype G] (K : Subgroup G) {R : Type} [CommRing R]
    (f h : G → R) (hf : IsBiInvariant K f) (hh : IsBiInvariant K h) :
    IsBiInvariant K (conv f h) := by
  intro k₁ k₂ x
  unfold conv
  rw [← Equiv.sum_comp (Equiv.mulLeft (k₁:G))]
  apply Finset.sum_congr rfl
  intro z _
  simp only [Equiv.coe_mulLeft]
  have e1 : f (k₁.val * z) = f z := by
    simpa using hf k₁ 1 z
  have e2 : h ((k₁.val * z)⁻¹ * (k₁.val * x * k₂.val)) = h (z⁻¹ * x) := by
    rw [show (k₁.val * z)⁻¹ * (k₁.val * x * k₂.val) = 1 * (z⁻¹ * x) * k₂.val by group]
    simpa using hh 1 k₂ (z⁻¹ * x)
  rw [e1, e2]

lemma inv_eq {G : Type} [Group G] (K : Subgroup G) {R : Type}
    (hyp : ∀ g : G, ∃ k₁ k₂ : K, g⁻¹ = k₁.val * g * k₂.val)
    (F : G → R) (hF : IsBiInvariant K F) (g : G) : F g⁻¹ = F g := by
  obtain ⟨k₁, k₂, e⟩ := hyp g
  rw [e, hF]

lemma comm_part {G : Type} [Group G] [Fintype G] (K : Subgroup G) {R : Type} [CommRing R]
    (hyp : ∀ g : G, ∃ k₁ k₂ : K, g⁻¹ = k₁.val * g * k₂.val)
    (f h : G → R) (hf : IsBiInvariant K f) (hh : IsBiInvariant K h) : conv f h = conv h f := by
  funext x
  rw [← inv_eq K hyp _ (conv_bi K f h hf hh) x]
  unfold conv
  conv_lhs => rw [← Equiv.sum_comp (Equiv.mulLeft x⁻¹)]
  apply Finset.sum_congr rfl
  intro z _
  simp only [Equiv.coe_mulLeft]
  have e1 : h ((x⁻¹ * z)⁻¹ * x⁻¹) = h z := by
    rw [show (x⁻¹ * z)⁻¹ * x⁻¹ = z⁻¹ by group, inv_eq K hyp h hh]
  have e2 : f (z⁻¹ * x) = f (x⁻¹ * z) := by
    rw [show z⁻¹ * x = (x⁻¹ * z)⁻¹ by group, inv_eq K hyp f hf]
  rw [e1, e2, mul_comm]

end OMA.W11_306250

open OMA.W11_306250 in
theorem OMA.solution : type_of% @OMA.S_mo_306250.main := by
  intro G _ _ K R _
  refine ⟨fun f h hf hh => ⟨?_, ?_, conv_bi K f h hf hh⟩,
    fun hyp f h hf hh => comm_part K hyp f h hf hh⟩
  · intro k₁ k₂ g; simp only [hf k₁ k₂ g, hh k₁ k₂ g]
  · intro r k₁ k₂ g; simp only [hf k₁ k₂ g]
