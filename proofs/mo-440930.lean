import OMAStatements.S_mo_440930
import Mathlib

namespace OMA.S_mo_440930.Sol

open CategoryTheory CategoryTheory.Limits MonoidalCategory

noncomputable def negId : 𝟭 (ModuleCat.{0} ℚ) ≅ 𝟭 (ModuleCat.{0} ℚ) :=
  NatIso.ofComponents (fun X => { hom := -𝟙 X, inv := -𝟙 X }) (by intros; simp)

lemma key (A M : ModuleCat.{0} ℚ) :
    (associatorNatIso (ModuleCat.{0} ℚ)).hom.app (A, 𝟙_ _, M) ≫
      (A ◁ (leftUnitorNatIso (ModuleCat.{0} ℚ) ≪≫ negId).hom.app M) =
      -((ρ_ A).hom ▷ M) := by
  have e2 : A ◁ (-(λ_ M).hom) = -(A ◁ (λ_ M).hom) := (tensorLeft A).map_neg
  show (α_ A (𝟙_ _) M).hom ≫ (A ◁ ((λ_ M).hom ≫ (-𝟙 M))) = _
  rw [Preadditive.comp_neg, Category.comp_id, e2, Preadditive.comp_neg, triangle]

lemma one_ne : ∀ (X : ModuleCat.{0} ℚ), (X ≅ 𝟙_ _) → 𝟙 X + 𝟙 X ≠ 0 := by
  intro X φ h
  have h2 : 𝟙 (𝟙_ (ModuleCat.{0} ℚ)) + 𝟙 _ = 0 := by
    have : φ.inv ≫ (𝟙 X + 𝟙 X) ≫ φ.hom = 0 := by rw [h]; simp
    simpa [Preadditive.add_comp, Preadditive.comp_add] using this
  have h3 := congrArg (fun f => f.hom (1 : ℚ)) h2
  simp at h3
  exact (two_ne_zero : (2:ℚ) ≠ 0) (by rw [← one_add_one_eq_two]; exact h3)

theorem sol : type_of% @OMA.S_mo_440930.main := by
  refine ⟨ModuleCat.{0} ℚ, inferInstance, inferInstance, ⟨inferInstance⟩, ⟨inferInstance⟩,
    ⟨inferInstance⟩, ⟨inferInstance⟩, ?_⟩
  refine ⟨associatorNatIso _, leftUnitorNatIso _ ≪≫ negId, 𝟙_ _, 𝟙_ _, ?_⟩
  intro h
  rw [key] at h
  set g := (ρ_ (𝟙_ (ModuleCat.{0} ℚ))).hom ▷ (𝟙_ (ModuleCat.{0} ℚ)) with hg
  have hgg : g + g = 0 := by
    calc g + g = g + -g := by rw [h]
      _ = 0 := add_neg_cancel g
  let gi := whiskerRightIso (ρ_ (𝟙_ (ModuleCat.{0} ℚ))) (𝟙_ (ModuleCat.{0} ℚ))
  have hgi : gi.hom = g := rfl
  apply one_ne _ (gi ≪≫ ρ_ _)
  have : (g + g) ≫ gi.inv = 𝟙 _ + 𝟙 _ := by
    rw [Preadditive.add_comp, ← hgi, gi.hom_inv_id]
  rw [← this, hgg, zero_comp]

end OMA.S_mo_440930.Sol

theorem OMA.solution : type_of% @OMA.S_mo_440930.main := OMA.S_mo_440930.Sol.sol
