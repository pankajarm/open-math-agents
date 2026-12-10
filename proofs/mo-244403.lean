import OMAStatements.S_mo_244403
import Mathlib

namespace OMA.W204_244403

open CategoryTheory CategoryTheory.PreGaloisCategory

lemma isGalois_of_iso {C : Type*} [Category C] [GaloisCategory C] {A X : C} [IsGalois A]
    [IsConnected X] (e : A ≅ X) : IsGalois X := by
  let F := GaloisCategory.getFiberFunctor C
  rw [isGalois_iff_pretransitive F]
  refine ⟨fun x y => ?_⟩
  obtain ⟨σ, hσ⟩ := MulAction.exists_smul_eq (Aut A) (F.map e.inv x) (F.map e.inv y)
  refine ⟨e.symm ≪≫ σ ≪≫ e, ?_⟩
  change F.map (e.inv ≫ σ.hom ≫ e.hom) x = y
  change F.map σ.hom (F.map e.inv x) = F.map e.inv y at hσ
  rw [Functor.map_comp, Functor.map_comp, FintypeCat.comp_apply, FintypeCat.comp_apply, hσ,
    ← FintypeCat.comp_apply, ← Functor.map_comp, e.inv_hom_id, CategoryTheory.Functor.map_id,
    FintypeCat.id_apply]

end OMA.W204_244403

open CategoryTheory CategoryTheory.PreGaloisCategory OMA.W204_244403 in
theorem OMA.solution : type_of% @OMA.S_mo_244403.main := by
  intro C _ _ X _ closed
  let F := GaloisCategory.getFiberFunctor C
  have h1 : closed → ∀ (A : C) [IsGalois A] (f : A ⟶ X), IsIso f := by
    intro hc A _ f
    have : Epi f := epi_of_nonempty_of_isConnected F f
    obtain ⟨s, hs⟩ := hc A f
    have : Epi s := epi_of_nonempty_of_isConnected F s
    have : IsSplitMono s := IsSplitMono.mk' ⟨f, hs⟩
    have : IsIso s := isIso_of_epi_of_isSplitMono s
    have : f = inv s := by
      rw [← cancel_epi s, hs, IsIso.hom_inv_id]
    rw [this]; infer_instance
  refine ⟨⟨h1, ?_⟩, ?_⟩
  · intro h Y _ f _
    obtain ⟨A, g, _⟩ := exists_hom_from_galois_of_connected F Y
    have := h A (g ≫ f)
    exact ⟨inv (g ≫ f) ≫ g, by simp⟩
  · intro hc
    obtain ⟨A, g, _⟩ := exists_hom_from_galois_of_connected F X
    have := h1 hc A g
    exact isGalois_of_iso (asIso g)

