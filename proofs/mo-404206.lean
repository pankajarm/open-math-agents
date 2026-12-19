import OMAStatements.S_mo_404206
import Mathlib

namespace OMA.W3009.M404206

open AlgebraicGeometry CategoryTheory Opposite OMA.S_mo_404206

universe u v w m

variable {C : Type v} [Category.{w} C]

def idArrow : C ⥤ Arrow C where
  obj X := Arrow.mk (𝟙 X)
  map f := Arrow.homMk f f (by simp)

def toId (a : Arrow C) : idArrow.obj a.left ⟶ a := Arrow.homMk (𝟙 a.left) a.hom (by simp [idArrow])

lemma isSheaf_of_over {A : Type*} [Category A] (J : GrothendieckTopology C) (P : Cᵒᵖ ⥤ A)
    (h : ∀ x : C, Presheaf.IsSheaf (J.over x) ((Over.forget x).op ⋙ P)) :
    Presheaf.IsSheaf J P := by
  intro E X S hS
  have H := h X E ((Sieve.overEquiv (Over.mk (𝟙 X))).symm S)
    (J.overEquiv_symm_mem_over (Over.mk (𝟙 X)) S hS)
  intro x hx
  let x' : Presieve.FamilyOfElements ((Over.forget X).op ⋙ P ⋙ coyoneda.obj (op E))
      ((Sieve.overEquiv (Over.mk (𝟙 X))).symm S).arrows :=
    fun Y g hg => x g.left hg
  have hx' : x'.Compatible := by
    intro Y1 Y2 Z g1 g2 f1 f2 h1 h2 heq
    exact hx g1.left g2.left h1 h2 (congrArg CommaMorphism.left heq)
  obtain ⟨t, ht, hu⟩ := H x' hx'
  refine ⟨t, ?_, ?_⟩
  · intro Y f hf
    have := ht (Y := Over.mk f) (Over.homMk f (by simp)) hf
    exact this
  · intro t' ht'
    apply hu
    intro Y g hg
    exact ht' g.left hg

lemma toId_slice {x : C} {a b : Over x} (g : b ⟶ a) :
    toId ((slice x).obj b) ≫ (slice x).map g = idArrow.map g.left ≫ toId ((slice x).obj a) := by
  apply Arrow.hom_ext
  · simp [toId, idArrow, slice]
  · simp [toId, idArrow, slice]

section
variable (J : GrothendieckTopology C) (R : Cᵒᵖ ⥤ RingCat.{u})

lemma cart_iso (N : CartesianFamilies.{u, v, w, m} J R) (a : Arrow C) :
    IsIso (N.obj.presheaf.map (toId a).op) := by
  apply N.property.2
  show IsIso (𝟙 a.left)
  infer_instance

noncomputable def sliceIso (N : CartesianFamilies.{u, v, w, m} J R) (x : C) :
    (slice x).op ⋙ N.obj.presheaf ≅ (Over.forget x).op ⋙ (idArrow.op ⋙ N.obj.presheaf) :=
  NatIso.ofComponents (fun a =>
      @asIso _ _ _ _ (N.obj.presheaf.map (toId ((slice x).obj a.unop)).op)
        (cart_iso J R N ((slice x).obj a.unop)))
    (by
      intro a b g
      show N.obj.presheaf.map ((slice x).map g.unop).op ≫
          N.obj.presheaf.map (toId ((slice x).obj b.unop)).op =
        N.obj.presheaf.map (toId ((slice x).obj a.unop)).op ≫
          N.obj.presheaf.map (idArrow.map g.unop.left).op
      refine (N.obj.presheaf.map_comp _ _).symm.trans
        ((congrArg N.obj.presheaf.map ?_).trans (N.obj.presheaf.map_comp _ _))
      exact congrArg Quiver.Hom.op (toId_slice g.unop))

lemma psi_sheaf (N : CartesianFamilies.{u, v, w, m} J R) :
    Presheaf.IsSheaf J (idArrow.op ⋙ N.obj.presheaf) :=
  isSheaf_of_over J _ (fun x => (Presheaf.isSheaf_of_iso_iff (sliceIso J R N x)).mp (N.property.1 x))

noncomputable def Phi : Modules.{u, v, w, m} J R ⥤ CartesianFamilies.{u, v, w, m} J R :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ PresheafOfModules.pushforward₀ Arrow.leftFunc R)
    (fun M => ⟨fun x => Functor.op_comp_isSheaf_of_isSheaf (Over.forget x) (J.over x) J
        M.obj.presheaf M.property,
      fun a b f hf => by
        have : IsIso (Arrow.leftFunc.map f) := hf
        show IsIso (M.obj.presheaf.map (Arrow.leftFunc.map f).op)
        infer_instance⟩)

noncomputable def Psi : CartesianFamilies.{u, v, w, m} J R ⥤ Modules.{u, v, w, m} J R :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙
    (PresheafOfModules.pushforward₀ idArrow (Arrow.leftFunc.op ⋙ R) :
      PresheafOfModules.{m} (Arrow.leftFunc.op ⋙ R) ⥤ PresheafOfModules.{m} R))
    (fun N => psi_sheaf J R N)

noncomputable def eta : 𝟭 (Modules.{u, v, w, m} J R) ≅ Phi J R ⋙ Psi J R :=
  NatIso.ofComponents (fun M => Iso.refl _) (by intros; rfl)

lemma toId_comm {a b : (Arrow C)ᵒᵖ} (f : a ⟶ b) :
    toId b.unop ≫ f.unop = idArrow.map (Arrow.leftFunc.map f.unop) ≫ toId a.unop := by
  apply Arrow.hom_ext
  · show 𝟙 _ ≫ f.unop.left = f.unop.left ≫ 𝟙 _
    simp
  · show b.unop.hom ≫ f.unop.right = f.unop.left ≫ a.unop.hom
    exact (Arrow.w f.unop).symm

noncomputable def epsPre (N : CartesianFamilies.{u, v, w, m} J R) :
    N.obj.presheaf ⟶ (((Psi J R ⋙ Phi J R).obj N).obj).presheaf where
  app a := N.obj.presheaf.map (toId a.unop).op
  naturality a b f := by
    show N.obj.presheaf.map f ≫ N.obj.presheaf.map (toId b.unop).op =
      N.obj.presheaf.map (toId a.unop).op ≫
        N.obj.presheaf.map (idArrow.map (Arrow.leftFunc.map f.unop)).op
    refine (N.obj.presheaf.map_comp _ _).symm.trans
      ((congrArg N.obj.presheaf.map ?_).trans (N.obj.presheaf.map_comp _ _))
    exact congrArg Quiver.Hom.op (toId_comm f)

lemma epsPre_smul (N : CartesianFamilies.{u, v, w, m} J R) (a : (Arrow C)ᵒᵖ)
    (r : (Arrow.leftFunc.op ⋙ R).obj a) (x : N.obj.obj a) :
    (epsPre J R N).app a (r • x) = r • (epsPre J R N).app a x := by
  have hg : (Arrow.leftFunc.op ⋙ R).map (toId a.unop).op r = r := by
    show R.map (𝟙 (op a.unop.left)) r = r
    simp
    rfl
  have := N.obj.map_smul (toId a.unop).op r x
  rw [hg] at this
  exact this

noncomputable def epsHom (N : CartesianFamilies.{u, v, w, m} J R) :
    N.obj ⟶ ((Psi J R ⋙ Phi J R).obj N).obj :=
  PresheafOfModules.homMk (epsPre J R N) (epsPre_smul J R N)

instance epsHom_isIso (N : CartesianFamilies.{u, v, w, m} J R) : IsIso (epsHom J R N) := by
  have : IsIso (epsPre J R N) := by
    have : ∀ a, IsIso ((epsPre J R N).app a) := fun a => cart_iso J R N a.unop
    exact NatIso.isIso_of_isIso_app _
  have : IsIso ((PresheafOfModules.toPresheaf _).map (epsHom J R N)) := this
  exact isIso_of_reflects_iso _ (PresheafOfModules.toPresheaf _)

noncomputable def epsInv : 𝟭 (CartesianFamilies.{u, v, w, m} J R) ≅ Psi J R ⋙ Phi J R :=
  NatIso.ofComponents (fun N => ObjectProperty.isoMk _ (asIso (epsHom J R N))) (by
    intro N N' g
    apply ObjectProperty.hom_ext
    apply PresheafOfModules.hom_ext
    intro a
    ext x
    exact (PresheafOfModules.naturality_apply g.hom (toId a.unop).op x).symm)

theorem general : Nonempty (Modules.{u, v, w, m} J R ≌ CartesianFamilies.{u, v, w, m} J R) :=
  ⟨CategoryTheory.Equivalence.mk (Phi J R) (Psi J R) (eta J R) (epsInv J R).symm⟩

end

end OMA.W3009.M404206

theorem OMA.W3009.aux.{u, v, w, m} : type_of% @OMA.S_mo_404206.main.{u, v, w, m} := by
  intro C _ S p _ _
  exact OMA.W3009.M404206.general _ _

theorem OMA.solution : type_of% @OMA.S_mo_404206.main := OMA.W3009.aux
