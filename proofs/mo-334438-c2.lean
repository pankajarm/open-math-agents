import OMAStatements.S_mo_334438_c2
import Mathlib

/-!
# Proof for `mo-334438-c2`: Modding out by isomorphisms, multiplicative systems, and preadditive categories

Credit: @pankajarm (corrected edition and proofs of Questions 1 and 3); extending parent
statement `mo-334438` (PR #138275, blob `2104473c3a6e`) by `@harryxo` and first and sole proof
on upstream `main` (PR #204999, blob `8cc1bee36d6d`) by `@faddat`.

Conjunct 1 preserves `@faddat`'s proof of Question 2. Conjunct 2 proves that in every category
`C`, the class of all isomorphisms unconditionally forms a multiplicative system (Stacks
Project, Tag 04VB). Conjunct 3 refutes the headline claim of Question 1 using the one-object
preadditive category of `2 × 2` integer matrices: for `E₁₁ = !![1, 0; 0, 0]` and the swap
isomorphism `S = !![0, 1; 1, 0]`, `E₁₁ ≫ 1 ≫ E₁₁ = E₁₁` is not `~`-equivalent to
`E₁₁ ≫ S ≫ E₁₁ = 0`, and `E₁₁ ~ -E₁₁` while `E₁₁ + E₁₁ ≠ 0` is not `~`-equivalent to
`-E₁₁ + E₁₁ = 0`.
-/

namespace OMA_mo_334438_c2_Proof

open CategoryTheory OMA.S_mo_334438_c2

universe v u

private theorem isomorphisms_isMultiplicativeSystem (C : Type u) [Category.{v} C] :
    IsMultiplicativeSystem (MorphismProperty.isomorphisms C) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro X
    change IsIso (𝟙 X)
    infer_instance
  · intro X Y Z f g hf hg
    change IsIso (f ≫ g)
    have : IsIso f := hf
    have : IsIso g := hg
    infer_instance
  · intro X Y Z t g ht
    have : IsIso t := ht
    refine ⟨X, 𝟙 X, g ≫ inv t, ?_, ?_⟩
    · change IsIso (𝟙 X); infer_instance
    · simp
  · intro X Y Z t g ht
    have : IsIso t := ht
    refine ⟨X, 𝟙 X, inv t ≫ g, ?_, ?_⟩
    · change IsIso (𝟙 X); infer_instance
    · simp
  · intro X Y Z f g t ht hfg
    have : IsIso t := ht
    refine ⟨X, 𝟙 X, ?_, ?_⟩
    · change IsIso (𝟙 X); infer_instance
    · rw [(cancel_mono t).mp hfg]
  · intro X Y Z f g t ht hfg
    have : IsIso t := ht
    refine ⟨Z, 𝟙 Z, ?_, ?_⟩
    · change IsIso (𝟙 Z); infer_instance
    · rw [(cancel_epi t).mp hfg]

private abbrev M2 := Matrix (Fin 2) (Fin 2) ℤ

private inductive M2Obj : Type
  | star

local instance : Category.{0} M2Obj where
  Hom _ _ := M2
  id _ := 1
  comp f g := f * g
  id_comp f := one_mul f
  comp_id f := mul_one f
  assoc f g h := mul_assoc f g h

local instance : Preadditive M2Obj where
  homGroup _ _ := inferInstanceAs (AddCommGroup M2)
  add_comp _ _ _ f f' g := add_mul (R := M2) f f' g
  comp_add _ _ _ f g g' := mul_add (R := M2) f g g'

private def M2PreadditiveCat : PreadditiveCategory.{0, 0} where
  carrier := M2Obj
  category := inferInstance
  preadditive := inferInstance

private def e11 : M2 := Matrix.of ![![1, 0], ![0, 0]]
private def swapMat : M2 := Matrix.of ![![0, 1], ![1, 0]]

private lemma not_morphRel_zero {C : Type*} [Category C] [Preadditive C] {X Y : C}
    (f : X ⟶ Y) (hf : f ≠ 0) : ¬ MorphRel f (0 : X ⟶ Y) := by
  rintro ⟨x, y, h⟩
  apply hf
  have hzero1 : (0 : X ⟶ Y) ≫ y.inv = 0 := by
    have ha := Preadditive.add_comp X Y Y (0 : X ⟶ Y) 0 y.inv
    rw [zero_add] at ha
    exact left_eq_add.mp ha
  have hzero2 : x.hom ≫ (0 : X ⟶ Y) = 0 := by
    have ha := Preadditive.comp_add X X Y x.hom (0 : X ⟶ Y) 0
    rw [zero_add] at ha
    exact left_eq_add.mp ha
  have h1 : x.hom ≫ (0 : X ⟶ Y) ≫ y.inv = x.hom ≫ (x.inv ≫ f ≫ y.hom) ≫ y.inv := by
    rw [← h]
  rw [hzero1, hzero2] at h1
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id] at h1
  exact h1.symm

private theorem counterexample_question1 :
    ∃ (C : PreadditiveCategory.{0, 0}),
      IsMultiplicativeSystem (MorphismProperty.isomorphisms C.carrier) ∧
      (∃ (X Y Z : C.carrier) (u : X ⟶ Y) (v : Y ⟶ Z) (y₁ y₂ : Y ≅ Y),
        ¬ MorphRel (u ≫ y₁.hom ≫ v) (u ≫ y₂.hom ≫ v)) ∧
      (∃ (X Y : C.carrier) (u₁ u₂ v : X ⟶ Y),
        MorphRel u₁ u₂ ∧ ¬ MorphRel (u₁ + v) (u₂ + v)) := by
  refine ⟨M2PreadditiveCat, isomorphisms_isMultiplicativeSystem M2PreadditiveCat.carrier, ?_, ?_⟩
  · let y₁ : M2Obj.star ≅ M2Obj.star := Iso.refl M2Obj.star
    let y₂ : M2Obj.star ≅ M2Obj.star :=
      { hom := swapMat
        inv := swapMat
        hom_inv_id := by show swapMat * swapMat = 1; decide
        inv_hom_id := by show swapMat * swapMat = 1; decide }
    let u : M2Obj.star ⟶ M2Obj.star := e11
    refine ⟨M2Obj.star, M2Obj.star, M2Obj.star, u, u, y₁, y₂, ?_⟩
    change ¬ MorphRel (u ≫ y₁.hom ≫ u) (u ≫ y₂.hom ≫ u)
    have h1 : u ≫ y₁.hom ≫ u = u := by
      show e11 * (1 * e11) = e11; decide
    have h2 : u ≫ y₂.hom ≫ u = 0 := by
      show e11 * (swapMat * e11) = 0; decide
    rw [h1, h2]
    exact not_morphRel_zero u (by show e11 ≠ 0; decide)
  · let negIso : M2Obj.star ≅ M2Obj.star :=
      { hom := (-1 : M2)
        inv := (-1 : M2)
        hom_inv_id := by show (-1 : M2) * (-1 : M2) = 1; decide
        inv_hom_id := by show (-1 : M2) * (-1 : M2) = 1; decide }
    let u₁ : M2Obj.star ⟶ M2Obj.star := e11
    let u₂ : M2Obj.star ⟶ M2Obj.star := -e11
    refine ⟨M2Obj.star, M2Obj.star, u₁, u₂, u₁, ?_, ?_⟩
    · refine ⟨Iso.refl M2Obj.star, negIso, ?_⟩
      show (-e11 : M2) = 1 * (e11 * (-1 : M2))
      decide
    · change ¬ MorphRel (u₁ + u₁) (u₂ + u₁)
      have h2 : u₂ + u₁ = 0 := by
        show -e11 + e11 = 0; decide
      rw [h2]
      exact not_morphRel_zero (u₁ + u₁) (by show e11 + e11 ≠ 0; decide)

private theorem main_proof : type_of% @OMA.S_mo_334438_c2.main.{v, u} := by
  refine ⟨⟨{
    toCategoryStruct := OMA.S_mo_334438_c2.additiveCategoryStruct
    id_comp := fun F => ObjectProperty.FullSubcategory.ext (Functor.id_comp F.obj)
    comp_id := fun F => ObjectProperty.FullSubcategory.ext (Functor.comp_id F.obj)
    assoc := fun F G H => ObjectProperty.FullSubcategory.ext (Functor.assoc F.obj G.obj H.obj)
  }, rfl⟩, ?_, counterexample_question1⟩
  intro C _
  exact isomorphisms_isMultiplicativeSystem C

end OMA_mo_334438_c2_Proof

theorem OMA.solution : type_of% @OMA.S_mo_334438_c2.main :=
  OMA_mo_334438_c2_Proof.main_proof
