import OMAStatements.S_mo_349659
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_349659.main := by
  intro G _
  refine ⟨⟨⟨⊥, rfl⟩, ?_, ?_⟩, ⟨⟨⊥, ?_⟩, ?_, ?_⟩, ?_⟩
  · intro H K hKH hH
    rw [Set.mem_singleton_iff] at hH ⊢
    subst hH
    exact le_bot_iff.mp hKH
  · intro g H hH
    rw [Set.mem_singleton_iff] at hH ⊢
    subst hH
    exact Subgroup.map_bot _
  · show Finite (⊥ : Subgroup G)
    infer_instance
  · intro H K hKH hH
    have hH' : Finite H := hH
    show Finite K
    exact Finite.of_injective (Subgroup.inclusion hKH) (Subgroup.inclusion_injective hKH)
  · intro g H hH
    have hH' : Finite H := hH
    show Finite (H.map (OMA.S_mo_349659.conjHom g))
    have hs : ((H.map (OMA.S_mo_349659.conjHom g) : Subgroup G) : Set G).Finite := by
      rw [Subgroup.coe_map]
      exact (Set.toFinite (H : Set G)).image _
    exact hs.to_subtype
  · intro 𝒞 h𝒞
    refine ⟨⟨⊥, ?_⟩, ?_, ?_⟩
    · rw [Set.mem_sInter]
      intro ℱ hℱ
      obtain ⟨⟨H, hH⟩, h2, _⟩ := h𝒞 ℱ hℱ
      exact h2 H ⊥ bot_le hH
    · intro H K hKH hH
      rw [Set.mem_sInter] at hH ⊢
      intro ℱ hℱ
      exact (h𝒞 ℱ hℱ).2.1 H K hKH (hH ℱ hℱ)
    · intro g H hH
      rw [Set.mem_sInter] at hH ⊢
      intro ℱ hℱ
      exact (h𝒞 ℱ hℱ).2.2 g H (hH ℱ hℱ)
