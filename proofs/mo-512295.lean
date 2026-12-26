import OMAStatements.S_mo_512295
import Mathlib
open CategoryTheory Opposite

theorem OMA.solution : type_of% @OMA.S_mo_512295.main := by
  intro C P _ _ E R e hcounit K T hK hT L adj
  classical
  have hpt : ∀ {X Y : OMA.S_mo_512295.SP} (p : X ⟶ Y), OMA.S_mo_512295.LocalAcyclic p →
      SSet.modelCategoryQuillen.I.rlp (p.app (Opposite.op OMA.S_mo_512295.pt)) := by
    intro X Y p hp A B i hi
    constructor
    intro f g sq
    obtain ⟨m, U, q, hs, hl⟩ := hp OMA.S_mo_512295.pt i hi f g sq.w
    obtain ⟨j, t, -⟩ := hs PUnit.unit
    obtain ⟨l, h1, h2⟩ := hl j
    let sg : OMA.S_mo_512295.pt ⟶ U j := CategoryTheory.ConcreteCategory.ofHom (ContinuousMap.const _ t)
    have hsg : sg ≫ q j = CategoryTheory.CategoryStruct.id _ := by
      ext x
    exact ⟨⟨{ l := l ≫ X.map sg.op
              fac_left := by
                rw [← CategoryTheory.Category.assoc, h1, CategoryTheory.Category.assoc,
                  ← X.map_comp, ← op_comp, hsg, op_id, X.map_id, CategoryTheory.Category.comp_id]
              fac_right := by
                rw [CategoryTheory.Category.assoc, p.naturality, ← CategoryTheory.Category.assoc,
                  h2, CategoryTheory.Category.assoc, ← Y.map_comp, ← op_comp, hsg, op_id, Y.map_id,
                  CategoryTheory.Category.comp_id] }⟩⟩
  have hR : ∀ c, OMA.S_mo_512295.Hyper T (R.obj c) := by
    intro c X Y p hp c'
    obtain ⟨α⟩ := hT c'
    have hiso : CategoryTheory.IsIso (E.map ((T c').map p)) := by
      have h0 : CategoryTheory.IsIso ((OMA.S_mo_512295.atPt ⋙ K c').map p) := hK c' _ (hpt p hp)
      exact (CategoryTheory.NatIso.isIso_map_iff α p).mpr h0
    have key : (fun f : (T c').obj Y ⟶ R.obj c => (T c').map p ≫ f) =
        (e.homEquiv _ _) ∘ (fun h => E.map ((T c').map p) ≫ h) ∘ (e.homEquiv _ _).symm := by
      funext f
      simp only [Function.comp]
      rw [← CategoryTheory.Adjunction.homEquiv_naturality_left_symm, Equiv.apply_symm_apply]
    rw [key]
    refine (e.homEquiv _ _).bijective.comp (Function.Bijective.comp ?_ (e.homEquiv _ _).symm.bijective)
    rw [Function.bijective_iff_has_inverse]
    exact ⟨fun h => CategoryTheory.inv (E.map ((T c').map p)) ≫ h, fun h => by simp, fun h => by simp⟩
  let R' := CategoryTheory.ObjectProperty.lift (OMA.S_mo_512295.Hyper T) R hR
  have ffR : R.FullyFaithful := e.fullyFaithfulROfIsIsoCounit
  haveI : R.Full := ffR.full
  haveI : R.Faithful := ffR.faithful
  haveI : (R' ⋙ (OMA.S_mo_512295.Hyper T).ι).Full := inferInstanceAs R.Full
  haveI : (R' ⋙ (OMA.S_mo_512295.Hyper T).ι).Faithful := inferInstanceAs R.Faithful
  haveI : R'.Faithful := CategoryTheory.Functor.Faithful.of_comp R' (OMA.S_mo_512295.Hyper T).ι
  haveI : R'.Full := CategoryTheory.Functor.Full.of_comp_faithful R' (OMA.S_mo_512295.Hyper T).ι
  let adj2 : (OMA.S_mo_512295.Hyper T).ι ⋙ E ⊣ R' :=
    e.restrictFullyFaithful (iC := (OMA.S_mo_512295.Hyper T).ι) (iD := CategoryTheory.Functor.id C)
      (CategoryTheory.ObjectProperty.fullyFaithfulι _) (CategoryTheory.Functor.FullyFaithful.id C)
      (CategoryTheory.Iso.refl _) (CategoryTheory.Iso.refl _)
  have hunit : CategoryTheory.IsIso adj.unit :=
    (CategoryTheory.Adjunction.Triple.isIso_unit_iff_isIso_counit ⟨adj, adj2⟩).mpr inferInstance
  refine ⟨hunit, ?_⟩
  have fwd : ∀ c, OMA.S_mo_512295.PointOrthogonal ((OMA.S_mo_512295.Hyper T).ι ⋙ E) (L.obj c) := by
    intro c A B f hf
    have key : (fun g : L.obj c ⟶ A => g ≫ f) =
        (adj.homEquiv _ _).symm ∘ (fun h => h ≫ ((OMA.S_mo_512295.Hyper T).ι ⋙ E).map f) ∘
          (adj.homEquiv _ _) := by
      funext g
      simp only [Function.comp]
      rw [← CategoryTheory.Adjunction.homEquiv_naturality_right, Equiv.symm_apply_apply]
    rw [key]
    refine (adj.homEquiv _ _).symm.bijective.comp (Function.Bijective.comp ?_ (adj.homEquiv _ _).bijective)
    rw [Function.bijective_iff_has_inverse]
    exact ⟨fun h => h ≫ CategoryTheory.inv (((OMA.S_mo_512295.Hyper T).ι ⋙ E).map f),
      fun h => by simp, fun h => by simp⟩
  intro F
  constructor
  · rintro ⟨c, ⟨φ⟩⟩ A B f hf
    have hb := fwd c f hf
    have key : (fun g : F ⟶ A => g ≫ f) =
        (fun g : L.obj c ⟶ B => φ.inv ≫ g) ∘ (fun g : L.obj c ⟶ A => g ≫ f) ∘
          (fun g : F ⟶ A => φ.hom ≫ g) := by
      funext g
      simp
    rw [key]
    refine Function.Bijective.comp ?_ (hb.comp ?_)
    · rw [Function.bijective_iff_has_inverse]
      exact ⟨fun g => φ.hom ≫ g, fun g => by simp, fun g => by simp⟩
    · rw [Function.bijective_iff_has_inverse]
      exact ⟨fun g => φ.inv ≫ g, fun g => by simp, fun g => by simp⟩
  · intro hF
    let U := (OMA.S_mo_512295.Hyper T).ι ⋙ E
    let ε := adj.counit.app F
    have hε : CategoryTheory.IsIso (U.map ε) := by
      have t : adj.unit.app (U.obj F) ≫ U.map ε = 𝟙 _ := adj.right_triangle_components F
      have : IsIso (adj.unit.app (U.obj F) ≫ U.map ε) := by rw [t]; infer_instance
      exact IsIso.of_isIso_comp_left (adj.unit.app (U.obj F)) (U.map ε)
    obtain ⟨g, hg⟩ := (hF ε hε).2 (CategoryTheory.CategoryStruct.id F)
    have h2 : ε ≫ g = CategoryTheory.CategoryStruct.id _ := by
      apply (fwd (U.obj F) ε hε).1
      have hg' : g ≫ ε = 𝟙 F := hg
      show (ε ≫ g) ≫ ε = 𝟙 _ ≫ ε
      rw [Category.assoc, hg']
      exact (Category.comp_id _).trans (Category.id_comp _).symm
    exact ⟨U.obj F, ⟨⟨ε, g, h2, hg⟩⟩⟩
