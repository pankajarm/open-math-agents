import OMAStatements.S_mo_466573
import Mathlib

theorem OMA.W203.aux466573.{u} :
    ∀ (N M : Type u) [CStarAlgebra N] [WStarAlgebra N] [PartialOrder N] [StarOrderedRing N]
      [CStarAlgebra M] [WStarAlgebra M] [PartialOrder M] [StarOrderedRing M]
      (φ : N ≃⋆ₐ[ℂ] M) (ω : M →ₗ[ℂ] ℂ),
      OMA.S_mo_466573.IsNormalState ω →
        OMA.S_mo_466573.IsNormalState (ω ∘ₗ (φ : N →⋆ₐ[ℂ] M).toLinearMap) := by
  intro N M _ _ _ _ _ _ _ _ φ ω hω
  obtain ⟨⟨hpos, h1⟩, hn⟩ := hω
  let e : N ≃o M := OrderIsoClass.toOrderIso φ
  refine ⟨⟨fun x hx => ?_, ?_⟩, ?_⟩
  · exact hpos (φ x) (by simpa using OrderHomClass.mono φ hx)
  · simp [h1]
  · intro ι _ _ _ x a hsa hmono hlub
    have hlub' : IsLUB (Set.range fun i => φ (x i)) (φ a) := by
      have : (Set.range fun i => φ (x i)) = e '' Set.range x := by
        rw [← Set.range_comp]; rfl
      rw [this]
      exact (e.isLUB_image' (s := Set.range x) (x := a)).mpr hlub
    exact hn ι (fun i => φ (x i)) (φ a) (fun i => (hsa i).map φ)
      (fun i j hij => OrderHomClass.mono φ (hmono hij)) hlub'

theorem OMA.solution : type_of% @OMA.S_mo_466573.main := OMA.W203.aux466573

