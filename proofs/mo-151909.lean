import OMAStatements.S_mo_151909
import Mathlib

-- Credit: @pankajarm

theorem OMA.szego_aux {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (H : Submodule ℂ E) [CompleteSpace H] (Ψ : H →L[ℂ] ℂ) :
    ∃! k : H,
      (∀ f : H, Ψ f = @inner ℂ _ _ k f) ∧
      (∀ f : E, Ψ ⟨H.starProjection f, H.starProjection_apply_mem f⟩ =
        @inner ℂ _ _ (k : E) f) := by
  set k : H := (InnerProductSpace.toDual ℂ H).symm Ψ with hk
  have h1 : ∀ f : H, Ψ f = @inner ℂ _ _ k f := fun f => by
    rw [hk, InnerProductSpace.toDual_symm_apply]
  refine ⟨k, ⟨h1, fun f => ?_⟩, ?_⟩
  · rw [h1, Submodule.coe_inner]
    show @inner ℂ _ _ (k : E) (H.starProjection f) = _
    rw [← Submodule.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.mpr k.2]
  · rintro k' ⟨hk', -⟩
    apply (InnerProductSpace.toDual ℂ H).injective
    ext f
    rw [InnerProductSpace.toDual_apply_apply, InnerProductSpace.toDual_apply_apply, ← hk', h1]

theorem OMA.solution : type_of% @OMA.S_mo_151909.main :=
  fun H _ Ψ => OMA.szego_aux H Ψ
