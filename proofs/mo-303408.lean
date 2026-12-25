import OMAStatements.S_mo_303408

namespace OMA.S_mo_303408.Sol3

open CategoryTheory OMA.S_mo_303408

theorem comp_eq {X Y X' Y' : Type 1} [Category.{0} X] [Category.{0} Y] [Category.{0} X'] [Category.{0} Y']
    {fs : Y ⥤ X} {fd : X ⥤ Y} (adj : fs ⊣ fd) {fs' : Y' ⥤ X'} {fd' : X' ⥤ Y'} (adj' : fs' ⊣ fd')
    {aX : X ⥤ X'} {aY : Y ⥤ Y'} (α : aY ⋙ fs' ⟶ fs ⋙ aX) (M : X) :
    comparison adj adj' α M = adj'.homEquiv _ _ (α.app (fd.obj M) ≫ aX.map (adj.counit.app M)) := by
  simp [comparison, Adjunction.homEquiv_unit]

theorem nat {X Y X' Y' : Type 1} [Category.{0} X] [Category.{0} Y] [Category.{0} X'] [Category.{0} Y']
    {fs : Y ⥤ X} {fd : X ⥤ Y} (adj : fs ⊣ fd) {fs' : Y' ⥤ X'} {fd' : X' ⥤ Y'} (adj' : fs' ⊣ fd')
    {aX : X ⥤ X'} {aY : Y ⥤ Y'} (α : aY ⋙ fs' ⟶ fs ⋙ aX) (M N : X) (u : M ⟶ N) :
    aY.map (fd.map u) ≫ comparison adj adj' α N = comparison adj adj' α M ≫ fd'.map (aX.map u) := by
  rw [comp_eq, comp_eq, ← Adjunction.homEquiv_naturality_left, ← Adjunction.homEquiv_naturality_right]
  congr 1
  have h := α.naturality (fd.map u)
  simp only [Functor.comp_map] at h
  rw [reassoc_of% h, Category.assoc, ← aX.map_comp, ← aX.map_comp]
  congr 2
  simp

theorem tr {X Y X' Y' : Type 1} [Category.{0} X] [Category.{0} Y] [Category.{0} X'] [Category.{0} Y']
    {fs : Y ⥤ X} {fd : X ⥤ Y} (adj : fs ⊣ fd) {fs' : Y' ⥤ X'} {fd' : X' ⥤ Y'} (adj' : fs' ⊣ fd')
    {aX : X ⥤ X'} {aY : Y ⥤ Y'} (α : aY ⋙ fs' ⟶ fs ⋙ aX) (M : X) :
    fs'.map (comparison adj adj' α M) ≫ adj'.counit.app (aX.obj M) =
      α.app (fd.obj M) ≫ aX.map (adj.counit.app M) := by
  rw [comp_eq]
  simp [Adjunction.homEquiv_unit]

end OMA.S_mo_303408.Sol3

open CategoryTheory OMA.S_mo_303408.Sol3 in
theorem OMA.solution : type_of% @OMA.S_mo_303408.main := by
  intro X Y Z X' Y' Z' _ _ _ _ _ _ aX aY aZ fs fd adjf fs' fd' adjf' α
  refine ⟨fun M N u => nat adjf adjf' α M N u, ?_, ?_, ?_⟩
  · intro b
    refine forall_congr' fun M => ?_
    rw [comp_eq]
    constructor
    · intro h
      rw [← h]
      simp [Adjunction.homEquiv_unit]
    · intro h
      rw [h]
      simp [Adjunction.homEquiv_unit]
  · intro W W' _ _ aW T T' τ M N u
    rw [reassoc_of% (nat adjf adjf' α _ _ (T.map u))]
    simp only [Category.assoc, ← fd'.map_comp]
    congr 2
    exact τ.naturality u
  · intro gs gd adjg gs' gd' adjg' hs hd adjh hs' hd' adjh' ε ε' αg αh hcomp M
    have k1 := Adjunction.rightAdjointUniq_hom_app_counit (adjh.ofNatIsoLeft ε.symm) (adjg.comp adjf) M
    have k2 := Adjunction.rightAdjointUniq_hom_app_counit (adjh'.ofNatIsoLeft ε'.symm) (adjg'.comp adjf') (aX.obj M)
    apply ((adjg'.comp adjf').homEquiv _ _).symm.injective
    simp only [OMA.S_mo_303408.directIso, Adjunction.homEquiv_counit, Functor.comp_map, Functor.map_comp, Category.assoc] at k1 k2 ⊢
    simp [Adjunction.comp_counit_app] at k1 k2 ⊢
    rw [k2]
    have n1 := ε'.hom.naturality (OMA.S_mo_303408.comparison adjh adjh' αh M)
    simp only [Functor.comp_map] at n1
    rw [reassoc_of% n1, tr, reassoc_of% (hcomp (hd.obj M)), ← aX.map_comp, ← k1]
    have n2 := congrArg fs'.map (adjg'.counit.naturality (OMA.S_mo_303408.comparison adjf adjf' α M))
    simp only [Functor.comp_map, Functor.id_map, Functor.map_comp] at n2
    rw [reassoc_of% n2, tr]
    have n3 := congrArg fs'.map (tr adjg adjg' αg (fd.obj M))
    simp only [Functor.map_comp] at n3
    rw [reassoc_of% n3]
    have n4 := congrArg fs'.map (αg.naturality (((adjh.ofNatIsoLeft ε.symm).rightAdjointUniq (adjg.comp adjf)).hom.app M))
    simp only [Functor.comp_map, Functor.map_comp] at n4
    rw [reassoc_of% n4]
    have n5 := α.naturality (gs.map (((adjh.ofNatIsoLeft ε.symm).rightAdjointUniq (adjg.comp adjf)).hom.app M))
    have n6 := α.naturality (adjg.counit.app (fd.obj M))
    simp only [Functor.comp_map, Functor.id_obj, Functor.comp_obj] at n5 n6
    rw [reassoc_of% n6, reassoc_of% n5]
    simp only [Functor.map_comp]
