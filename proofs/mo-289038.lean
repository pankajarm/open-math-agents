import OMAStatements.S_mo_289038
import Mathlib
-- Credit: @pankajarm
open CategoryTheory MonoidalCategory BraidedCategory

theorem OMA.solution : type_of% @OMA.S_mo_289038.main := by
  intro R _ C _ _ _ _ _ ħ hc t ht
  refine ⟨fun t' ht' X Y => hc _ _ _ _ (by rw [ht', ht]), ?_, ?_⟩
  · intro X X' Y Y' f g
    apply hc
    rw [← Linear.comp_smul, ← Linear.smul_comp, ht, ht, Preadditive.comp_sub,
      Preadditive.sub_comp, Category.comp_id, Category.id_comp,
      ← Category.assoc, braiding_naturality, Category.assoc, braiding_naturality,
      Category.assoc]
  · intro X Y
    apply hc
    rw [← Linear.smul_comp _ _ _ _ (t X Y), ← Linear.comp_smul _ _ _ (β_ X Y).hom _ (t Y X), ht, ht, Preadditive.comp_sub,
      Preadditive.sub_comp, Category.comp_id, Category.id_comp, Category.assoc]
