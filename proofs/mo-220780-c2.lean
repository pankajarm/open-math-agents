import OMAStatements.S_mo_220780_c2
import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers

open CategoryTheory Limits

theorem OMA.solution : type_of% @OMA.S_mo_220780_c2.main := by
  intro D _ _ _ J _ F
  let : HasLimit F := hasLimit_of_equalizer_and_product F
  refine ⟨limit.cone F, ?_⟩
  intro X _ A τ h
  let c : X → Cone F := fun x =>
    { pt := A.obj x
      π := { app := fun j => (τ j).app x
             naturality := by
               intro i j f
               erw [Functor.const_obj_map, Category.id_comp]
               exact (h i j f x).symm } }
  let u : A ⟶ (Functor.const X).obj (limit F) :=
    { app := fun x => limit.lift F (c x)
      naturality := by
        intro x y g
        erw [Functor.const_obj_map, Category.comp_id]
        apply limit.hom_ext
        intro j
        erw [Category.assoc, limit.lift_π, limit.lift_π]
        have hn := (τ j).naturality g
        erw [Functor.const_obj_map, Category.comp_id] at hn
        exact hn }
  refine ⟨u, fun x j => limit.lift_π (c x) j, ?_⟩
  intro v hv
  apply NatTrans.ext
  funext x
  apply limit.hom_ext (F := F)
  intro j
  exact (hv x j).trans (limit.lift_π (c x) j).symm
