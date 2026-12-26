import OMAStatements.S_mo_309353
import Mathlib

namespace OMA_H_O
open OMA.S_mo_309353 Topology
open scoped InnerProductSpace
universe u v

lemma tests_iff {G X Y : Type u} [Group G] [MulAction G X] [MulAction G Y]
    (x : X) (y : Y) (F : Finset G) :
    Tests x y F ↔ Covers (MulAction.stabilizer G x : Set G)
        (MulAction.stabilizer G y : Set G) F := by
  constructor
  · intro h g
    obtain ⟨f, hf, a, ha, hy⟩ := h g
    refine ⟨f, hf, a, ha, (a * f)⁻¹ * g, ?_, by group⟩
    change ((a * f)⁻¹ * g) • y = y
    rw [mul_smul, ← hy, ← mul_smul a f y, inv_smul_smul]
  · intro h g
    obtain ⟨f, hf, a, ha, b, hb, hg⟩ := h g
    refine ⟨f, hf, a, ha, ?_⟩
    have hb' : b • y = y := hb
    rw [hg, mul_smul, hb', mul_smul]

lemma covers_mono {G : Type u} [Group G] {U V U' V' : Set G} {F : Finset G}
    (hU : U ⊆ U') (hV : V ⊆ V') (h : Covers U V F) : Covers U' V' F := by
  intro g
  obtain ⟨f, hf, a, ha, b, hb, hg⟩ := h g
  exact ⟨f, hf, a, hU ha, b, hV hb, hg⟩

lemma roelcke_iff (G : Type u) [Group G] [TopologicalSpace G] [NonarchimedeanGroup G] :
    Roelcke G ↔ DiscretePairs G := by
  constructor
  · intro h X Y _ _ x y hx hy
    obtain ⟨F, hF⟩ := h _ (Filter.inter_mem (hx.mem_nhds (one_smul G x))
      (hy.mem_nhds (one_smul G y)))
    exact ⟨F, (tests_iff x y F).2
      (covers_mono Set.inter_subset_left Set.inter_subset_right hF)⟩
  · intro h W hW
    obtain ⟨V, hV⟩ := NonarchimedeanGroup.is_nonarchimedean W hW
    have hs : MulAction.stabilizer G ((1 : G) : G ⧸ (V : Subgroup G)) = (V : Subgroup G) :=
      MulAction.stabilizer_quotient _
    have ho : IsOpen {a : G | a • ((1 : G) : G ⧸ (V : Subgroup G)) = ((1 : G) : G ⧸ (V : Subgroup G))} := by
      change IsOpen (MulAction.stabilizer G ((1 : G) : G ⧸ (V : Subgroup G)) : Set G)
      rw [hs]
      exact V.isOpen
    obtain ⟨F, hF⟩ := h _ _ _ _ ho ho
    refine ⟨F, ?_⟩
    rw [tests_iff, hs] at hF
    exact covers_mono hV hV hF

lemma sampling {G : Type u} [Group G] (U V : Subgroup G) (F : Finset G)
    (h : Covers (U : Set G) (V : Set G) F) : Sampling.{u,v} U V F := by
  intro E _ _ π ξ W hd hV hU
  let L : W →ₗ[ℂ] (↥F → ℂ) :=
    LinearMap.pi fun f => (innerSL ℂ (π f.val ξ)).toLinearMap.comp W.subtype
  have hL : ∀ w : W, ∀ f : ↥F, L w f = ⟪π f.val ξ, (w : E)⟫_ℂ := fun w f => rfl
  have hinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    have h1 : ∀ g : G, ⟪π g ξ, (w : E)⟫_ℂ = 0 := by
      intro g
      obtain ⟨f, hf, a, ha, b, hb, rfl⟩ := h g
      have e : π (a * f * b) ξ = π a (π f ξ) := by
        rw [map_mul, map_mul]
        change π a (π f (π b ξ)) = _
        rw [hV b hb]
      rw [e]
      nth_rewrite 1 [← hU a ha w]
      rw [LinearIsometryEquiv.inner_map_map, ← hL w ⟨f, hf⟩, hw]
      rfl
    have h2 : ∀ v ∈ Submodule.span ℂ (Set.range fun g => π g ξ), ⟪v, (w : E)⟫_ℂ = 0 := by
      intro v hv
      induction hv using Submodule.span_induction with
      | mem v hv => obtain ⟨g, rfl⟩ := hv; exact h1 g
      | zero => simp
      | add a b _ _ ha hb => rw [inner_add_left, ha, hb, add_zero]
      | smul c a _ ha => rw [inner_smul_left, ha, mul_zero]
    have h3 : (w : E) = 0 := hd.eq_zero_of_inner_right ℂ h2
    exact Subtype.ext h3
  refine ⟨⟨L, hinj, hL⟩, Module.Finite.of_injective L hinj, ?_⟩
  simpa using LinearMap.finrank_le_finrank_of_injective hinj

end OMA_H_O

theorem OMA.solution : type_of% @OMA.S_mo_309353.main := by
  intro G _ _ _
  refine ⟨OMA_H_O.roelcke_iff G, ?_⟩
  intro X Y _ _ x y F
  exact ⟨OMA_H_O.tests_iff x y F,
    fun h => OMA_H_O.sampling _ _ F ((OMA_H_O.tests_iff x y F).1 h)⟩
