import OMAStatements.S_mo_352851
import Mathlib

namespace OMA.P_mo_352851

open CategoryTheory CategoryTheory.Abelian DerivedCategory
open CategoryTheory.Pretriangulated CategoryTheory.Limits

lemma ex {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
    (T : Triangle D) (hT : T ∈ distTriang D) (n : ℤ) {Z : D}
    (f : Z ⟶ T.obj₂⟦n⟧) (hf : f ≫ T.mor₂⟦n⟧' = 0) :
    ∃ g : Z ⟶ T.obj₁⟦n⟧, g ≫ T.mor₁⟦n⟧' = f := by
  obtain ⟨(g : Z ⟶ T.obj₁⟦n⟧), hg⟩ := Triangle.coyoneda_exact₂ _ (Triangle.shift_distinguished T hT n) f (by
    change f ≫ (n.negOnePow • T.mor₂⟦n⟧') = 0
    rw [Linear.comp_units_smul, hf, smul_zero])
  refine ⟨n.negOnePow • g, ?_⟩
  rw [hg]
  change _ = g ≫ (n.negOnePow • T.mor₁⟦n⟧')
  rw [Linear.comp_units_smul, Linear.units_smul_comp]

lemma ex' {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
    {P Q R : D} (a : P ⟶ Q) (b : Q ⟶ R) (c : R ⟶ P⟦(1 : ℤ)⟧)
    (hT : Triangle.mk a b c ∈ distTriang D) (n : ℤ) {Z : D}
    (f : Z ⟶ Q⟦n⟧) (hf : f ≫ b⟦n⟧' = 0) :
    ∃ g : Z ⟶ P⟦n⟧, g ≫ a⟦n⟧' = f := ex _ hT n f hf

lemma zr {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
    (T : Triangle D) (hT : T ∈ distTriang D) (n : ℤ) :
    T.mor₁⟦n⟧' ≫ T.mor₂⟦n⟧' = 0 := by
  rw [← Functor.map_comp, comp_distTriang_mor_zero₁₂ T hT, Functor.map_zero]

section
variable {C : Type 1} [Category.{1} C] [Abelian C]
    [HasDerivedCategory.{1} C] [HasExt.{0} C] (Z : C) {A B : C} {K : DerivedCategory C}

noncomputable def edge
    (p : K ⟶ (singleFunctor C 0).obj B) (n : ℕ) :
    ShiftedHom ((singleFunctor C 0).obj Z) K (n : ℤ) →+ Ext.{0} Z B n :=
  Ext.homAddEquiv.symm.toAddMonoidHom.comp (Preadditive.rightComp _ (p⟦(n : ℤ)⟧'))

lemma edge_zero (p : K ⟶ (singleFunctor C 0).obj B) (n : ℕ)
    (x : ShiftedHom ((singleFunctor C 0).obj Z) K (n : ℤ)) :
    edge Z p n x = 0 ↔ x ≫ p⟦(n : ℤ)⟧' = 0 := by
  change Ext.homAddEquiv.symm (x ≫ p⟦(n : ℤ)⟧') = 0 ↔ _
  exact EmbeddingLike.map_eq_zero_iff

lemma add_cast (n r : ℕ) : ((r + 2 : ℕ) : ℤ) + (n : ℤ) = ((n + (r + 2) : ℕ) : ℤ) := by
  push_cast; ring

lemma post_hom {r : ℕ} (κ : Ext.{0} B A (r + 2)) (n : ℕ) (x : Ext.{0} Z B n) :
    (κ.postcomp Z (rfl : n + (r + 2) = n + (r + 2)) x).hom =
      x.hom ≫ κ.hom⟦(n : ℤ)⟧' ≫
        (shiftFunctorAdd' (DerivedCategory C) _ _ _ (add_cast n r)).inv.app _ := by
  change (x.comp κ rfl).hom = _
  rw [Ext.comp_hom]
  rfl

lemma post_zero {r : ℕ} (κ : Ext.{0} B A (r + 2)) (n : ℕ) (x : Ext.{0} Z B n) :
    κ.postcomp Z (rfl : n + (r + 2) = n + (r + 2)) x = 0 ↔ x.hom ≫ κ.hom⟦(n : ℤ)⟧' = 0 := by
  rw [← EmbeddingLike.map_eq_zero_iff (f := Ext.homAddEquiv)]
  change (κ.postcomp Z _ x).hom = 0 ↔ _
  rw [post_hom, ← Category.assoc]
  exact Preadditive.IsIso.comp_right_eq_zero _ _

variable {r : ℕ} (δ : ((singleFunctor C 0).obj A)⟦((r + 2 : ℕ) : ℤ)⟧ ⟶ K⟦(1 : ℤ)⟧)

lemma one_cast (n : ℕ) : (1 : ℤ) + (n : ℤ) = ((n + 1 : ℕ) : ℤ) := by
  push_cast; ring

noncomputable def phi (n : ℕ) : Ext.{0} Z A (n + (r + 2)) →+
    ShiftedHom ((singleFunctor C 0).obj Z) K ((n + 1 : ℕ) : ℤ) :=
  (Preadditive.rightComp _
    ((shiftFunctorAdd' (DerivedCategory C) _ _ _ (add_cast n r)).hom.app _ ≫
      δ⟦(n : ℤ)⟧' ≫ (shiftFunctorAdd' (DerivedCategory C) _ _ _ (one_cast n)).inv.app K)).comp
    Ext.homAddEquiv.toAddMonoidHom

lemma phi_apply (n : ℕ) (x : Ext.{0} Z A (n + (r + 2))) :
    phi Z δ n x = x.hom ≫ (shiftFunctorAdd' (DerivedCategory C) _ _ _ (add_cast n r)).hom.app _ ≫
      δ⟦(n : ℤ)⟧' ≫ (shiftFunctorAdd' (DerivedCategory C) _ _ _ (one_cast n)).inv.app K := rfl

variable (κ : Ext.{0} B A (r + 2)) (p : K ⟶ (singleFunctor C 0).obj B)
  (hT : Triangle.mk p κ.hom δ ∈ distTriang _)
include hT

lemma range_edge (n : ℕ) :
    (edge Z p n).range = (κ.postcomp Z (rfl : n + (r + 2) = n + (r + 2))).ker := by
  ext x
  rw [AddMonoidHom.mem_ker, post_zero]
  constructor
  · rintro ⟨y, rfl⟩
    have h : (edge Z p n y).hom = y ≫ p⟦(n : ℤ)⟧' :=
      Ext.homAddEquiv.apply_symm_apply (y ≫ p⟦(n : ℤ)⟧')
    have h2 : p⟦(n : ℤ)⟧' ≫ κ.hom⟦(n : ℤ)⟧' = 0 := zr _ hT n
    rw [h, Category.assoc, h2, comp_zero]
  · intro h
    obtain ⟨g, hg⟩ := ex _ hT n x.hom h
    refine ⟨g, ?_⟩
    apply Ext.homAddEquiv.injective
    exact (Ext.homAddEquiv.apply_symm_apply (g ≫ p⟦(n : ℤ)⟧')).trans hg

lemma ker_phi (n : ℕ) :
    (phi Z δ n).ker = (κ.postcomp Z (rfl : n + (r + 2) = n + (r + 2))).range := by
  have hT' := rot_of_distTriang _ hT
  ext x
  rw [AddMonoidHom.mem_ker, phi_apply]
  constructor
  · intro h
    rw [← Category.assoc, ← Category.assoc, Preadditive.IsIso.comp_right_eq_zero] at h
    obtain ⟨g, hg⟩ := ex' κ.hom δ _ hT' n _ h
    refine ⟨Ext.homAddEquiv.symm g, ?_⟩
    apply Ext.homAddEquiv.injective
    change (κ.postcomp Z _ _).hom = x.hom
    have hg' : g ≫ κ.hom⟦(n : ℤ)⟧' = x.hom ≫
      (shiftFunctorAdd' (DerivedCategory C) _ _ _ (add_cast n r)).hom.app _ := hg
    have h1 : (Ext.homAddEquiv.symm g : Ext.{0} Z B n).hom = g :=
      Ext.homAddEquiv.apply_symm_apply g
    rw [post_hom, h1, ← Category.assoc, hg', Category.assoc, Iso.hom_inv_id_app]
    exact Category.comp_id _
  · rintro ⟨y, rfl⟩
    have h2 : κ.hom⟦(n : ℤ)⟧' ≫ δ⟦(n : ℤ)⟧' = 0 := zr _ hT' n
    rw [post_hom]
    simp only [Category.assoc, Iso.inv_hom_id_app_assoc]
    rw [reassoc_of% h2]
    simp

lemma range_phi (n : ℕ) : (phi Z δ n).range = (edge Z p (n + 1)).ker := by
  have hT' := rot_of_distTriang _ (rot_of_distTriang _ hT)
  have nat := (shiftFunctorAdd' (DerivedCategory C) _ _ _ (one_cast n)).inv.naturality p
  have nat' : (p⟦(1 : ℤ)⟧')⟦(n : ℤ)⟧' ≫
      (shiftFunctorAdd' (DerivedCategory C) _ _ _ (one_cast n)).inv.app _ =
      (shiftFunctorAdd' (DerivedCategory C) _ _ _ (one_cast n)).inv.app _ ≫
        p⟦((n + 1 : ℕ) : ℤ)⟧' := nat
  have h2 : δ⟦(n : ℤ)⟧' ≫ (-p⟦(1 : ℤ)⟧')⟦(n : ℤ)⟧' = 0 := zr _ hT' n
  rw [Functor.map_neg, Preadditive.comp_neg, neg_eq_zero] at h2
  ext x
  rw [AddMonoidHom.mem_ker, edge_zero]
  constructor
  · rintro ⟨y, rfl⟩
    rw [phi_apply]
    simp only [Category.assoc]
    rw [← nat', reassoc_of% h2]
    simp
  · intro h
    obtain ⟨g, hg⟩ := ex' δ (-p⟦(1 : ℤ)⟧') _ hT' n
      (x ≫ (shiftFunctorAdd' (DerivedCategory C) _ _ _ (one_cast n)).hom.app K) (by
        rw [Functor.map_neg, Preadditive.comp_neg, neg_eq_zero,
          ← Preadditive.IsIso.comp_right_eq_zero _
            ((shiftFunctorAdd' (DerivedCategory C) _ _ _ (one_cast n)).inv.app _),
          Category.assoc, Category.assoc, nat', Iso.hom_inv_id_app_assoc]
        exact h)
    have hg' : g ≫ δ⟦(n : ℤ)⟧' =
      x ≫ (shiftFunctorAdd' (DerivedCategory C) _ _ _ (one_cast n)).hom.app K := hg
    refine ⟨Ext.homAddEquiv.symm
      (g ≫ (shiftFunctorAdd' (DerivedCategory C) _ _ _ (add_cast n r)).inv.app _), ?_⟩
    rw [phi_apply]
    have h1 : (Ext.homAddEquiv.symm (g ≫ (shiftFunctorAdd' (DerivedCategory C) _ _ _
        (add_cast n r)).inv.app _) : Ext.{0} Z A (n + (r + 2))).hom = _ :=
      Ext.homAddEquiv.apply_symm_apply _
    rw [h1, Category.assoc, Iso.inv_hom_id_app_assoc, reassoc_of% hg', Iso.hom_inv_id_app]
    exact Category.comp_id _

lemma final (n : ℕ) :
    (edge Z p n).range = (κ.postcomp Z (rfl : n + (r + 2) = n + (r + 2))).ker ∧
      Nonempty ((Ext.{0} Z A (n + (r + 2)) ⧸
        (κ.postcomp Z (rfl : n + (r + 2) = n + (r + 2))).range) ≃+
          (edge Z p (n + 1)).ker) :=
  ⟨range_edge Z δ κ p hT n,
    ⟨(QuotientAddGroup.quotientAddEquivOfEq (ker_phi Z δ κ p hT n).symm).trans
      ((QuotientAddGroup.quotientKerEquivRange (phi Z δ n)).trans
        (AddEquiv.addSubgroupCongr (range_phi Z δ κ p hT n)))⟩⟩

end

end OMA.P_mo_352851

theorem OMA.solution : type_of% @OMA.S_mo_352851.main := by
  intro X _ A B r κ K p δ hT d n
  exact OMA.P_mo_352851.final (OMA.S_mo_352851.etaleZ X) δ κ p hT n
