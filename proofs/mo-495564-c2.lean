import OMAStatements.S_mo_495564_c2

open CategoryTheory CategoryTheory.SimplicialCategory SSet Simplicial

namespace MappingSpaceTest

private lemma corner {K : SSet.{0}} [KanComplex K] {x y z : K _⦋0⦌}
    (f : Edge x y) (g : Edge x z) : Nonempty (Edge y z) := by
  have eq : stdSimplex.δ (1 : Fin 2) ≫ yonedaEquiv.symm f.edge =
      stdSimplex.δ (1 : Fin 2) ≫ yonedaEquiv.symm g.edge := by
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm,
      f.src_eq, g.src_eq]
  obtain ⟨h, hh⟩ := KanComplex.hornFilling
    (horn₂₀.isPushout.desc (yonedaEquiv.symm f.edge) (yonedaEquiv.symm g.edge) eq)
  have hf := horn₂₀.isPushout.inl_desc _ _ eq
  have hg := horn₂₀.isPushout.inr_desc _ _ eq
  rw [hh, horn₂₀.ι₀₁, horn.ι_ι_assoc] at hf
  rw [hh, horn₂₀.ι₀₂, horn.ι_ι_assoc] at hg
  refine ⟨Edge.mk (yonedaEquiv (stdSimplex.δ (0 : Fin 3) ≫ h)) ?_ ?_⟩
  · have d : stdSimplex.{0}.δ (1 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) =
        stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) :=
          (stdSimplex.δ_comp_δ (i := (0 : Fin 2)) (j := 1) (by decide)).symm
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, d, Category.assoc, hf,
      stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.apply_symm_apply, f.tgt_eq]
  · have d : stdSimplex.{0}.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) =
        stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) := by rfl
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, d, Category.assoc, hg,
      stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.apply_symm_apply, g.tgt_eq]

private lemma path {K : SSet.{0}} [KanComplex K] {x y : K _⦋0⦌} :
    π₀.mk x = π₀.mk y ↔ Nonempty (Edge x y) := by
  refine ⟨fun h => ?_, fun ⟨e⟩ => π₀.sound e⟩
  rw [π₀.mk_eq_mk_iff] at h
  induction h with
  | rel _ _ h => exact h
  | refl x => exact ⟨Edge.id x⟩
  | symm x _ _ ih => exact corner ih.some (Edge.id x)
  | trans x _ _ _ _ ih jh => exact corner (corner ih.some (Edge.id x)).some jh.some

variable {C : Type} [SmallCategory C] [SimplicialCategory C] {X Y Z : C}

private def cls (f : X ⟶ Y) := π₀.mk (homEquiv' X Y f)

private lemma post (f : X ⟶ Y) (g : Y ⟶ Z) :
    mapπ₀ (eHomWhiskerLeft SSet X g) (cls f) = cls (f ≫ g) := by
  unfold cls homEquiv'
  rw [Equiv.trans_apply, Equiv.trans_apply, eHomEquiv_comp]
  rfl

private lemma pre (f : X ⟶ Y) (g : Y ⟶ Z) :
    mapπ₀ (eHomWhiskerRight SSet f Z) (cls g) = cls (f ≫ g) := by
  unfold cls homEquiv'
  rw [Equiv.trans_apply, Equiv.trans_apply, eHomEquiv_comp]
  rfl

private lemma rep (a : π₀ (sHom X Y)) : ∃ f : X ⟶ Y, cls f = a := by
  obtain ⟨x, rfl⟩ := π₀.mk_surjective a
  obtain ⟨f, rfl⟩ := (homEquiv' X Y).surjective x
  exact ⟨f, rfl⟩

private lemma back (f : X ⟶ Y) (g : Y ⟶ X) (h : cls (f ≫ g) = cls (𝟙 X)) (Z : C) :
    Function.LeftInverse (mapπ₀ (eHomWhiskerLeft SSet Z g))
      (mapπ₀ (eHomWhiskerLeft SSet Z f)) := by
  intro a
  obtain ⟨k, rfl⟩ := rep (X := Z) (Y := X) a
  rw [post, post, Category.assoc, ← pre, h, pre, Category.comp_id]

end MappingSpaceTest

open MappingSpaceTest

theorem OMA.solution : type_of% @OMA.S_mo_495564_c2.main := by
  intro C _ _ _ X Y f
  refine ⟨fun _ => path, ?_, ?_⟩
  · rintro ⟨g, h, k⟩ Z
    exact ⟨(back f g (path.mpr h) Z).injective, (back g f (path.mpr k) Z).surjective⟩
  · intro h
    obtain ⟨a, ha⟩ := (h Y).2 (cls (𝟙 Y))
    obtain ⟨g, rfl⟩ := rep (X := Y) (Y := X) a
    rw [post] at ha
    refine ⟨g, path.mp ?_, path.mp ha⟩
    change cls (f ≫ g) = cls (𝟙 X)
    apply (h X).1
    rw [post, post, Category.assoc, ← pre f (g ≫ f), ha, pre, Category.id_comp, Category.comp_id]
