import OMAStatements.S_mo_248964
import Mathlib
-- Credit: @pankajarm

namespace X199w8C

open OMA.S_mo_248964

lemma mem_fr {G : Type} [Group G] (g : G) :
    g ∈ finiteResidual G ↔ ∀ N : Subgroup G, N.Normal → Finite (G ⧸ N) → g ∈ N := by
  simp only [finiteResidual, Subgroup.mem_iInf]

lemma finite_comap {G : Type} [Group G] (φ : MulAut G) (N : Subgroup G) (h : Finite (G ⧸ N)) :
    Finite (G ⧸ N.comap φ.toMonoidHom) := by
  have hfi : N.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have : (N.comap φ.toMonoidHom).FiniteIndex := by
    constructor
    rw [Subgroup.index_comap_of_surjective N φ.surjective]
    exact hfi.index_ne_zero
  exact Subgroup.finite_quotient_of_finiteIndex

lemma fr_map {G : Type} [Group G] (φ : MulAut G) (g : G) (hg : g ∈ finiteResidual G) :
    φ g ∈ finiteResidual G := by
  rw [mem_fr] at hg ⊢
  intro N hN hf
  have := hg (N.comap φ.toMonoidHom) (hN.comap _) (finite_comap φ N hf)
  simpa using this

instance fr_normal (G : Type) [Group G] : (finiteResidual G).Normal := by
  constructor
  intro n hn g
  rw [mem_fr] at hn ⊢
  intro N hN hf
  exact hN.conj_mem n (hn N hN hf) g

end X199w8C

theorem OMA.solution : type_of% @OMA.S_mo_248964.main := by
  intro G _
  refine ⟨?_, ?_⟩
  · intro φ
    ext g
    simp only [Subgroup.mem_comap]
    constructor
    · intro h
      have := X199w8C.fr_map φ⁻¹ _ h
      simpa using this
    · intro h
      exact X199w8C.fr_map φ g h
  · refine ⟨X199w8C.fr_normal G, ?_⟩
    intro x hx
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    have hg : g ∉ OMA.S_mo_248964.finiteResidual G := by
      intro h
      exact hx ((QuotientGroup.eq_one_iff g).mpr h)
    rw [X199w8C.mem_fr] at hg
    push Not at hg
    obtain ⟨N, hN, hf, hgN⟩ := hg
    have hle : OMA.S_mo_248964.finiteResidual G ≤ N := by
      intro y hy
      rw [X199w8C.mem_fr] at hy
      exact hy N hN hf
    refine ⟨N.map (QuotientGroup.mk' (OMA.S_mo_248964.finiteResidual G)),
      hN.map _ (QuotientGroup.mk'_surjective _), ?_, ?_⟩
    · exact Finite.of_equiv _
        (QuotientGroup.quotientQuotientEquivQuotient (OMA.S_mo_248964.finiteResidual G) N hle).symm.toEquiv
    · rintro ⟨n, hn, hng⟩
      apply hgN
      have : n⁻¹ * g ∈ OMA.S_mo_248964.finiteResidual G := by
        rw [← QuotientGroup.eq]
        simpa using hng
      have := hle this
      have h2 : n * (n⁻¹ * g) ∈ N := N.mul_mem hn this
      simpa using h2
