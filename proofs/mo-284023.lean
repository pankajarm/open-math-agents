import OMAStatements.S_mo_284023
import Mathlib

namespace OMA_H_S
open CategoryTheory OMA.S_mo_284023

variable {k : Type*} [Field k] {C D : Type*} [Category C] [Category D] [Preadditive C] [Preadditive D]
  [Linear k C] [Linear k D]

lemma flip_bij (s : Serre k C) (X Y : C) :
    Function.Bijective ((s.dual X Y).toLinearMap.flip) := by
  haveI := s.finite X Y
  haveI := s.finite Y (s.S.obj X)
  have inj : Function.Injective ((s.dual X Y).toLinearMap.flip) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro h hh
    apply (Module.forall_dual_apply_eq_zero_iff k h).1
    intro φ
    obtain ⟨g, rfl⟩ := (s.dual X Y).surjective φ
    exact LinearMap.congr_fun hh g
  refine ⟨inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).1 inj⟩
  rw [Subspace.dual_finrank_eq, (s.dual X Y).finrank_eq, Subspace.dual_finrank_eq]

lemma comm (s : Serre k C) (t : Serre k D) (F : C ⥤ D) [F.IsEquivalence] [F.Additive] [F.Linear k] :
    Nonempty (s.S ⋙ F ≅ F ⋙ t.S) := by
  let m : ∀ X Y : C, (X ⟶ Y) ≃ₗ[k] (F.obj X ⟶ F.obj Y) := fun X Y =>
    LinearEquiv.ofBijective (F.mapLinearMap k) ⟨F.map_injective, F.map_surjective⟩
  have hm : ∀ (X Y : C) (g : X ⟶ Y), (m X Y).symm (F.map g) = g := fun X Y g =>
    (m X Y).symm_apply_apply g
  have ex : ∀ X : C, ∃ θ : F.obj (s.S.obj X) ⟶ t.S.obj (F.obj X),
      ∀ (Y : C) (g : X ⟶ Y) (h : Y ⟶ s.S.obj X),
        t.dual (F.obj X) (F.obj Y) (F.map g) (F.map h ≫ θ) = s.dual X Y g h := by
    intro X
    obtain ⟨θ, hθ⟩ := (flip_bij t (F.obj X) (F.obj (s.S.obj X))).2
      (((s.dual X (s.S.obj X)).toLinearMap.flip (𝟙 _)) ∘ₗ (m X (s.S.obj X)).symm.toLinearMap)
    refine ⟨θ, fun Y g h => ?_⟩
    rw [← t.right, ← F.map_comp]
    have := LinearMap.congr_fun hθ (F.map (g ≫ h))
    simp only [LinearMap.flip_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, hm] at this
    rw [this, s.right, Category.comp_id]
  choose θ hθ using ex
  have iso : ∀ X, IsIso (θ X) := by
    intro X
    apply isIso_of_yoneda_map_bijective
    intro Z
    have key : ∀ Y : C, Function.Bijective (fun x : F.obj Y ⟶ F.obj (s.S.obj X) => x ≫ θ X) := by
      intro Y
      have h1 : Function.Bijective (fun h : Y ⟶ s.S.obj X => F.map h ≫ θ X) := by
        have e : ∀ h : Y ⟶ s.S.obj X, (t.dual (F.obj X) (F.obj Y)).toLinearMap.flip (F.map h ≫ θ X)
            = ((s.dual X Y).toLinearMap.flip h) ∘ₗ (m X Y).symm.toLinearMap := by
          intro h
          apply LinearMap.ext
          intro g
          obtain ⟨g, rfl⟩ := (m X Y).surjective g
          simp only [LinearMap.flip_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
            LinearEquiv.symm_apply_apply]
          exact hθ X Y g h
        constructor
        · intro a b hab
          apply (flip_bij s X Y).1
          have := congrArg (t.dual (F.obj X) (F.obj Y)).toLinearMap.flip hab
          rw [e, e] at this
          apply LinearMap.ext
          intro g
          have := LinearMap.congr_fun this (m X Y g)
          simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] using this
        · intro y
          obtain ⟨h, hh⟩ := (flip_bij s X Y).2
            (((t.dual (F.obj X) (F.obj Y)).toLinearMap.flip y) ∘ₗ (m X Y).toLinearMap)
          refine ⟨h, (flip_bij t (F.obj X) (F.obj Y)).1 ?_⟩
          dsimp only
          rw [e, hh]
          apply LinearMap.ext
          intro g
          simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
      constructor
      · intro a b hab
        obtain ⟨a, rfl⟩ := F.map_surjective a
        obtain ⟨b, rfl⟩ := F.map_surjective b
        rw [h1.1 hab]
      · intro y
        obtain ⟨h, hh⟩ := h1.2 y
        exact ⟨F.map h, hh⟩
    let i := F.objObjPreimageIso Z
    constructor
    · intro a b hab
      have : i.hom ≫ a = i.hom ≫ b := (key _).1 (by
        simpa only [Category.assoc] using congrArg (fun z => i.hom ≫ z) hab)
      exact (cancel_epi i.hom).1 this
    · intro y
      obtain ⟨x, hx⟩ := (key _).2 (i.hom ≫ y)
      refine ⟨i.inv ≫ x, ?_⟩
      dsimp only at hx ⊢
      rw [Category.assoc, hx, i.inv_hom_id_assoc]
  refine ⟨NatIso.ofComponents (fun X => @asIso _ _ _ _ (θ X) (iso X)) ?_⟩
  intro X' X f
  change F.map (s.S.map f) ≫ θ X = θ X' ≫ t.S.map (F.map f)
  apply (flip_bij t (F.obj X) (F.obj (s.S.obj X'))).1
  apply LinearMap.ext
  intro g
  obtain ⟨g, rfl⟩ := F.map_surjective g
  simp only [LinearMap.flip_apply, LinearEquiv.coe_coe]
  rw [hθ, ← t.left, ← F.map_comp]
  have := hθ X' _ (f ≫ g) (𝟙 _)
  rw [F.map_id, Category.id_comp] at this
  rw [this, s.left, Category.id_comp]

def p (T : C ⥤ C) (T' : D ⥤ D) (F : C ⥤ D) (e : T ⋙ F ≅ F ⋙ T') (X : C) :
    ∀ m, F.obj ((pow T m).obj X) ≅ (pow T' m).obj (F.obj X)
  | 0 => Iso.refl _
  | m + 1 => e.app ((pow T m).obj X) ≪≫ T'.mapIso (p T T' F e X m)

lemma p_nat (T : C ⥤ C) (T' : D ⥤ D) (F : C ⥤ D) (e : T ⋙ F ≅ F ⋙ T') {X Y : C} (f : X ⟶ Y) :
    ∀ m, F.map ((pow T m).map f) ≫ (p T T' F e Y m).hom
      = (p T T' F e X m).hom ≫ (pow T' m).map (F.map f)
  | 0 => by
    change F.map f ≫ 𝟙 _ = 𝟙 _ ≫ F.map f
    rw [Category.comp_id, Category.id_comp]
  | m + 1 => by
    change F.map (T.map ((pow T m).map f)) ≫ e.hom.app _ ≫ T'.map (p T T' F e Y m).hom
      = (e.hom.app _ ≫ T'.map (p T T' F e X m).hom) ≫ T'.map ((pow T' m).map (F.map f))
    have := e.hom.naturality ((pow T m).map f)
    simp only [Functor.comp_map] at this
    rw [reassoc_of% this, Category.assoc, ← T'.map_comp, ← T'.map_comp, p_nat T T' F e f m]

lemma p_add (T : C ⥤ C) (T' : D ⥤ D) (F : C ⥤ D) (e : T ⋙ F ≅ F ⋙ T') (X : C) (b : ℕ) :
    ∀ a, (p T T' F e X (b + a)).hom ≫ (powAdd T' b (F.obj X) a).hom
      = F.map (powAdd T b X a).hom ≫ (p T T' F e ((pow T b).obj X) a).hom
          ≫ (pow T' a).map (p T T' F e X b).hom
  | 0 => by
    change (p T T' F e X b).hom ≫ 𝟙 _ = F.map (𝟙 _) ≫ 𝟙 _ ≫ (p T T' F e X b).hom
    rw [F.map_id, Category.comp_id]
    erw [Category.id_comp, Category.id_comp]
  | a + 1 => by
    change (e.hom.app _ ≫ T'.map (p T T' F e X (b + a)).hom) ≫ T'.map (powAdd T' b (F.obj X) a).hom
      = F.map (T.map (powAdd T b X a).hom) ≫ (e.hom.app _ ≫ T'.map (p T T' F e ((pow T b).obj X) a).hom)
          ≫ T'.map ((pow T' a).map (p T T' F e X b).hom)
    have := e.hom.naturality (powAdd T b X a).hom
    simp only [Functor.comp_map] at this
    simp only [Category.assoc]
    rw [reassoc_of% this, ← T'.map_comp, ← T'.map_comp, ← T'.map_comp, p_add T T' F e X b a]

end OMA_H_S

open CategoryTheory OMA.S_mo_284023 OMA_H_S in
theorem OMA.solution : type_of% @OMA.S_mo_284023.main := by
  intro k _ C D _ _ _ _ _ _ _ _ s t F _ _ _ _
  obtain ⟨β⟩ := comm s t F
  refine ⟨⟨β⟩, fun n L => ?_⟩
  have e : s.twist n ⋙ F ≅ F ⋙ t.twist n :=
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft s.S (F.commShiftIso (-n)) ≪≫
      (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight β _ ≪≫ Functor.associator _ _ _
  let m : ∀ X Y : C, (X ⟶ Y) ≃ₗ[k] (F.obj X ⟶ F.obj Y) := fun X Y =>
    LinearEquiv.ofBijective (F.mapLinearMap k) ⟨F.map_injective, F.map_surjective⟩
  let q := p (s.twist n) (t.twist n) F e
  constructor
  · let φ : ∀ j, ((pow (s.twist n) j).obj L ⟶ L) ≃ₗ[k]
        ((pow (t.twist n) j).obj (F.obj L) ⟶ F.obj L) := fun j =>
      (m _ _).trans (Linear.homCongr k (q L j) (Iso.refl _))
    have hφ : ∀ j x, φ j x = (q L j).inv ≫ F.map x := by
      intro j x
      simp [φ, m, Linear.homCongr_apply]
      try rfl
    refine ⟨φ, ?_, ?_⟩
    · refine (hφ 0 (𝟙 L)).trans ?_
      change 𝟙 _ ≫ F.map (𝟙 L) = _
      rw [F.map_id]
      exact Category.id_comp _
    · intro a b x y
      rw [hφ, hφ, hφ, Iso.inv_comp_eq]
      unfold antiMul
      rw [F.map_comp, F.map_comp]
      have h1 := p_add (s.twist n) (t.twist n) F e L b a
      have h2 := p_nat (s.twist n) (t.twist n) F e y a
      change _ = (q L (b+a)).hom ≫ (powAdd _ _ _ _).hom ≫ _
      rw [reassoc_of% h1]
      congr 1
      simp only [q, Functor.map_comp, Category.assoc]
      rw [← Functor.map_comp_assoc, Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp,
        ← reassoc_of% h2, Iso.hom_inv_id_assoc]
  · let φ : ∀ j, (L ⟶ (pow (s.twist n) j).obj L) ≃ₗ[k]
        (F.obj L ⟶ (pow (t.twist n) j).obj (F.obj L)) := fun j =>
      (m _ _).trans (Linear.homCongr k (Iso.refl _) (q L j))
    have hφ : ∀ j x, φ j x = F.map x ≫ (q L j).hom := by
      intro j x
      simp [φ, m, Linear.homCongr_apply]
      try rfl
    refine ⟨φ, ?_, ?_⟩
    · refine (hφ 0 (𝟙 L)).trans ?_
      change F.map (𝟙 L) ≫ 𝟙 _ = _
      rw [F.map_id]
      exact Category.id_comp _
    · intro a b x y
      rw [hφ, hφ, hφ]
      unfold canMul
      have h1 := p_add (s.twist n) (t.twist n) F e L b a
      have h2 := p_nat (s.twist n) (t.twist n) F e y a
      have h3 : F.map (powAdd (s.twist n) b L a).inv ≫ (q L (b+a)).hom
          = (q _ a).hom ≫ (pow (t.twist n) a).map (q L b).hom ≫ (powAdd (t.twist n) b (F.obj L) a).inv := by
        rw [← cancel_mono (powAdd (t.twist n) b (F.obj L) a).hom]
        simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
        rw [h1, ← F.map_comp_assoc, Iso.inv_hom_id, F.map_id, Category.id_comp]
      rw [F.map_comp, F.map_comp, Category.assoc, Category.assoc, h3, reassoc_of% h2,
        Functor.map_comp, Category.assoc, Category.assoc]
