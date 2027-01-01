import OMAStatements.S_mo_427893_c2
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms
import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.Data.Finset.Defs

open CategoryTheory CategoryTheory.Limits OMA.S_mo_427893_c2

theorem OMA.solution : type_of% @OMA.S_mo_427893_c2.main := by
  intro C D _ _ _ _ _ L R _ adj coprods
  have image (X : C) (hc : Cpt X) : Cpt (L.obj X) := by
    intro ι Y f
    let V (j : ι) := R.obj (Y j)
    letI : IsIso (sigmaComparison R Y) := coprods ι Y
    obtain ⟨s,g,hg⟩ := hc ι V (adj.homEquiv X (∐ Y) f ≫ inv (sigmaComparison R Y))
    let Y' (j : s) := Y j.val
    have square : sigmaComparison R Y' ≫ R.map (subSum Y s) =
        subSum V s ≫ sigmaComparison R Y := by
      apply Sigma.hom_ext
      intro j
      rw [ι_comp_sigmaComparison_assoc, ← R.map_comp]
      unfold subSum
      rw [Sigma.ι_desc, Sigma.ι_desc_assoc, ι_comp_sigmaComparison]
    refine ⟨s, (adj.homEquiv X (∐ Y')).symm (g ≫ sigmaComparison R Y'), ?_⟩
    apply (adj.homEquiv X (∐ Y)).injective
    rw [adj.homEquiv_naturality_right, Equiv.apply_symm_apply, Category.assoc,
        square, ← Category.assoc, hg, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  constructor
  · intro I P hp
    refine ⟨fun i => image _ (hp.1 i), ?_⟩
    intro Y vanish
    have zero : IsZero (R.obj Y) := by
      apply hp.2
      intro i
      refine ⟨fun f g => ?_⟩
      apply (adj.homEquiv (P i) Y).symm.injective
      exact (vanish i).elim _ _
    apply (IsZero.iff_id_eq_zero Y).mpr
    apply R.map_injective
    exact zero.eq_of_src _ _
  · intro X Z a b h hc ι Y f
    obtain ⟨s,g,hg⟩ := image X hc ι Y (b ≫ f)
    refine ⟨s,a ≫ g,?_⟩
    rw [Category.assoc, hg, ← Category.assoc, h, Category.id_comp]
