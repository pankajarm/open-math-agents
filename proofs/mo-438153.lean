import OMAStatements.S_mo_438153
import Mathlib

open CategoryTheory CategoryTheory.Limits in
theorem OMA.solution : type_of% @OMA.S_mo_438153.main := by
  intro C _ _ X Y f
  constructor
  · rintro ⟨I, objects, i, c, ⟨hc⟩, e, d, hf⟩
    classical
    let legs : ∀ j, objects i ⟶ objects j := fun j =>
      if h : i = j then eqToHom (congrArg objects h) else 0
    let s : objects i ⟶ c.pt := hc.lift (Fan.mk (objects i) legs)
    have hs : s ≫ c.π.app (Discrete.mk i) = 𝟙 _ := by
      have := hc.fac (Fan.mk (objects i) legs) (Discrete.mk i)
      rw [this]
      simp [legs]
    subst hf
    exact IsSplitEpi.mk' ⟨d.inv ≫ s ≫ e.inv, by
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
      rw [reassoc_of% hs]
      simp⟩
  · intro hf
    let b := binaryBiconeOfIsSplitEpiOfKernel (kernelIsKernel f)
    let hb := isBilimitBinaryBiconeOfIsSplitEpiOfKernel (kernelIsKernel f)
    refine ⟨WalkingPair, _, WalkingPair.right,
      b.toCone, ⟨hb.isLimit⟩, Iso.refl _, Iso.refl _, ?_⟩
    show 𝟙 X ≫ f ≫ 𝟙 Y = f
    rw [Category.id_comp, Category.comp_id]
