import OMAStatements.S_mo_239190
import Mathlib

namespace OMA.W257

open OMA.S_mo_239190 OMA.S_mo_239190.GroupoidData

abbrev T := Multiplicative (ZMod 2)

instance instTopT : TopologicalSpace T := ⊥
instance instDiscT : DiscreteTopology T := ⟨rfl⟩

def triv : GroupoidData T T where
  r := id
  s := id
  unit := id
  mul a _ := a
  inv := id

lemma partA : ∃ (X A G : Type) (_ : TopologicalSpace X) (_ : TopologicalSpace A) (_ : Group G)
        (_ : MulAction Gᵐᵒᵖ X) (_ : MulAction Gᵐᵒᵖ A) (𝒢 : GroupoidData A X),
        Nontrivial G ∧ 𝒢.IsEtaleGroupoid ∧ LocallyCompactSpace X ∧ T2Space X ∧
        𝒢.Principal ∧ FreeAction G X ∧ IsGroupoidAction G 𝒢 ∧
        (semidirect G 𝒢).Principal ∧ (semidirect G 𝒢).EssentiallyPrincipal := by
  refine ⟨T, T, T, instTopT, instTopT, inferInstance, inferInstance, inferInstance, triv,
    inferInstance, ?_, inferInstance, inferInstance, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, continuous_of_discreteTopology, continuous_of_discreteTopology,
      continuous_of_discreteTopology, ?_, ?_, ?_⟩
    · refine ⟨fun x => rfl, fun x => rfl, fun a b h => ⟨rfl, h⟩, fun a b c _ _ => rfl,
        fun a => rfl, fun a => rfl, fun a => ⟨rfl, rfl⟩, fun a => rfl, fun a => rfl⟩
    · exact Topology.IsEmbedding.id
    · exact (continuous_fst).continuousOn
    · exact (Homeomorph.refl T).isLocalHomeomorph
  · intro a _; rfl
  · intro g x h
    have : x * g = x := by simpa [MulOpposite.smul_eq_mul_unop] using h
    simpa using this
  · intro g
    exact ⟨continuous_of_discreteTopology, continuous_of_discreteTopology, fun a => rfl,
      fun a => rfl, fun x => rfl, fun a => rfl, fun a b _ => rfl⟩
  · rintro ⟨γ, g⟩ h
    have h' : γ = γ * g := by simpa [semidirect, triv, MulOpposite.smul_eq_mul_unop] using h
    have hg : g = 1 := by
      have := congrArg (fun z => γ⁻¹ * z) h'
      simpa using this.symm
    subst hg
    rfl
  · intro F _ _ x hx
    apply subset_closure
    refine ⟨hx, ?_⟩
    rintro ⟨γ, g⟩ h1 h2
    have h1' : γ = x := h1
    have h2' : γ * g = x := by simpa [semidirect, triv, MulOpposite.smul_eq_mul_unop] using h2
    subst h1'
    have hg : g = 1 := by
      have := congrArg (fun z => γ⁻¹ * z) h2'
      simpa using this
    subst hg
    rfl

lemma partB : ∀ (X A G : Type) [TopologicalSpace X] [TopologicalSpace A] [Group G]
        [MulAction Gᵐᵒᵖ X] [MulAction Gᵐᵒᵖ A] (𝒢 : GroupoidData A X),
        𝒢.IsEtaleGroupoid → LocallyCompactSpace X → 𝒢.Principal → FreeAction G X →
        IsGroupoidAction G 𝒢 →
        ((semidirect G 𝒢).Principal ↔
          ∀ g : G, g ≠ 1 → ∀ γ : A, 𝒢.r γ ≠ MulOpposite.op g • 𝒢.s γ) := by
  intro X A G _ _ _ _ _ 𝒢 _ _ hP _ _
  constructor
  · intro h g hg γ hγ
    have := h (γ, g) hγ
    have := congrArg Prod.snd this
    exact hg this
  · intro h p hp
    obtain ⟨γ, g⟩ := p
    change 𝒢.r γ = MulOpposite.op g • 𝒢.s γ at hp
    by_cases hg : g = 1
    · subst hg
      rw [MulOpposite.op_one, one_smul] at hp
      have := hP γ hp
      change (γ, (1 : G)) = (𝒢.unit (𝒢.r γ), 1)
      rw [← this]
    · exact absurd hp (h g hg γ)

theorem main' : type_of% @OMA.S_mo_239190.main := ⟨partA, partB⟩

end OMA.W257

theorem OMA.solution : type_of% @OMA.S_mo_239190.main := OMA.W257.main'
