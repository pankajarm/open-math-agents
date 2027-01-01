import OMAStatements.S_mo_68839_c2
import Mathlib

namespace EquivRGamma
open CategoryTheory Limits OMA.S_mo_68839_c2

section
variable {G : Type} [Group G] {C D : Type 1} [Category.{0} C] [Category.{0} D]
    [Abelian C] [IsGrothendieckAbelian.{0} C] [Abelian D]

/-- The induced object of a monomorphism is a monomorphism: coproducts are exact in `C`. -/
private lemma ind_mono {X Y : C} (f : X ⟶ Y) [Mono f] :
    Mono ((evaluationLeftAdjoint C (SingleObj.star G)).map f) := by
  rw [NatTrans.mono_iff_mono_app]
  intro j
  have : AB4OfSize.{0} C := inferInstance
  change Mono (Sigma.desc fun g => f ≫ Sigma.ι (fun _ => Y) g)
  have e : (Sigma.desc fun g : (SingleObj.star G ⟶ j) => f ≫ Sigma.ι (fun _ => Y) g) = Limits.Sigma.map (fun _ => f) := by
    ext; simp
  rw [e]
  infer_instance

private instance : (evaluationLeftAdjoint C (SingleObj.star G)).PreservesMonomorphisms :=
  ⟨fun f _ => ind_mono f⟩

private lemma inj_forget (F : GObj G C) [Injective F] : Injective ((forgetG G C).obj F) :=
  Injective.injective_of_adjoint (evaluationAdjunctionRight C (SingleObj.star G)) F

private instance enough : EnoughInjectives (GObj G C) where
  presentation F := by
    let adj := evaluationAdjunctionLeft C (SingleObj.star G)
    let X := (forgetG G C).obj F
    have this0 : Injective ((evaluationRightAdjoint C (SingleObj.star G)).obj (Injective.under X)) :=
      Injective.injective_of_adjoint adj _
    have hm : Mono (adj.unit.app F) := by
      have : Mono (((evaluation (SingleObj G) C).obj (SingleObj.star G)).map (adj.unit.app F)) :=
        (SplitMono.mk _ (adj.left_triangle_components F)).mono
      rw [NatTrans.mono_iff_mono_app]
      intro j
      exact this
    have : Mono ((evaluationRightAdjoint C (SingleObj.star G)).map (Injective.ι X)) := by
      have := adj.isRightAdjoint
      infer_instance
    exact ⟨{ J := _, injective := this0,
             f := adj.unit.app F ≫ (evaluationRightAdjoint C (SingleObj.star G)).map (Injective.ι X),
             mono := mono_comp' hm this }⟩

/-- Forgetting the action turns an equivariant injective resolution into an injective resolution. -/
private noncomputable def under {F : GObj G C} (I : InjectiveResolution F) :
    InjectiveResolution ((forgetG G C).obj F) where
  cocomplex := ((forgetG G C).mapHomologicalComplex _).obj I.cocomplex
  injective n := inj_forget (I.cocomplex.X n)
  ι := (HomologicalComplex.singleMapHomologicalComplex (forgetG G C) (ComplexShape.up ℕ) 0).inv.app F ≫
    ((forgetG G C).mapHomologicalComplex _).map I.ι
  quasiIso := inferInstance

/-- Cohomology of a complex of `G`-objects, with the action forgotten. -/
private noncomputable def hIso (K : CochainComplex (GObj G D) ℕ) (n : ℕ) :
    (((forgetG G D).mapHomologicalComplex _).obj K).homology n ≅ (K.homology n).obj (SingleObj.star G) :=
  (K.sc n).mapHomologyIso (forgetG G D)

private lemma hIso_nat {K L : CochainComplex (GObj G D) ℕ} (φ : K ⟶ L) (n : ℕ) :
    HomologicalComplex.homologyMap (((forgetG G D).mapHomologicalComplex _).map φ) n ≫ (hIso L n).hom =
      (hIso K n).hom ≫ (HomologicalComplex.homologyMap φ n).app (SingleObj.star G) :=
  ShortComplex.mapHomologyIso_hom_naturality ((HomologicalComplex.shortComplexFunctor _ _ n).map φ) (forgetG G D)

/-- The action of `g` on a complex of `G`-objects, as a map of the underlying complexes. -/
private def actC (K : CochainComplex (GObj G C) ℕ) (g : SingleObj.star G ⟶ SingleObj.star G) :
    ((forgetG G C).mapHomologicalComplex (ComplexShape.up ℕ)).obj K ⟶
      ((forgetG G C).mapHomologicalComplex (ComplexShape.up ℕ)).obj K :=
  (NatTrans.mapHomologicalComplex ((evaluation (SingleObj G) C).map g) _).app K

private lemma hIso_act (K : CochainComplex (GObj G D) ℕ) (g : SingleObj.star G ⟶ SingleObj.star G) (n : ℕ) :
    HomologicalComplex.homologyMap (actC K g) n ≫ (hIso K n).hom = (hIso K n).hom ≫ (K.homology n).map g := by
  have h := NatTrans.app_homology ((evaluation (SingleObj G) D).map g) (K.sc n)
  have h' : (K.homology n).map g = (hIso K n).inv ≫ HomologicalComplex.homologyMap (actC K g) n ≫ (hIso K n).hom := h
  rw [h', Iso.hom_inv_id_assoc]

variable (Γ : C ⥤ D) [Γ.Additive]

/-- The underlying object of the equivariant derived functor is the usual one. -/
private noncomputable def comp {F : GObj G C} (I : InjectiveResolution F) (n : ℕ) :
    (((onG G Γ).rightDerived n).obj F).obj (SingleObj.star G) ≅ (Γ.rightDerived n).obj (F.obj (SingleObj.star G)) :=
  (forgetG G D).mapIso (I.isoRightDerivedObj (onG G Γ) n) ≪≫
    (hIso (((onG G Γ).mapHomologicalComplex _).obj I.cocomplex) n).symm ≪≫
    ((under I).isoRightDerivedObj Γ n).symm

private lemma under_ι {F : GObj G C} (I : InjectiveResolution F) :
    (under I).ι.f 0 = (I.ι.f 0).app (SingleObj.star G) := by
  simp only [under, HomologicalComplex.comp_f, HomologicalComplex.singleMapHomologicalComplex_inv_app_self]
  simp
  exact Category.id_comp _

private lemma glue {A B X Y A' B' X' Y' : D} {e : A ⟶ B} {h : X ≅ B} {p : X ⟶ Y} {e' : A' ⟶ B'} {h' : X' ≅ B'}
    {p' : X' ⟶ Y'} {α : A ⟶ A'} {β : B ⟶ B'} {χ : X ⟶ X'} {ψ : Y ⟶ Y'} (h1 : α ≫ e' = e ≫ β)
    (h2 : χ ≫ h'.hom = h.hom ≫ β) (h3 : p ≫ ψ = χ ≫ p') :
    α ≫ (e' ≫ h'.inv ≫ p') = (e ≫ h.inv ≫ p) ≫ ψ := by
  have h4 : β ≫ h'.inv = h.inv ≫ χ := by
    rw [Iso.comp_inv_eq, Category.assoc, h2, Iso.inv_hom_id_assoc]
  rw [reassoc_of% h1, reassoc_of% h4, Category.assoc, Category.assoc, h3]

private lemma comp_nat {F F' : GObj G C} (f : F ⟶ F') (I : InjectiveResolution F) (I' : InjectiveResolution F')
    (n : ℕ) : (((onG G Γ).rightDerived n).map f).app (SingleObj.star G) ≫ (comp Γ I' n).hom =
      (comp Γ I n).hom ≫ (Γ.rightDerived n).map (f.app (SingleObj.star G)) := by
  let φ := InjectiveResolution.desc f I' I
  have hφ : I.ι.f 0 ≫ φ.f 0 = f ≫ I'.ι.f 0 := InjectiveResolution.desc_commutes_zero f I' I
  have h1 := congrArg (fun t => t.app (SingleObj.star G))
    (InjectiveResolution.isoRightDerivedObj_hom_naturality f I I' φ hφ (onG G Γ) n)
  have h2 := hIso_nat (((onG G Γ).mapHomologicalComplex _).map φ) n
  have h3 := InjectiveResolution.isoRightDerivedObj_inv_naturality (f.app (SingleObj.star G)) (under I) (under I')
    (((forgetG G C).mapHomologicalComplex _).map φ) (by
      rw [under_ι, under_ι]; exact congrArg (fun t => t.app (SingleObj.star G)) hφ) Γ n
  exact glue h1 h2 h3

private lemma comp_act {F : GObj G C} (I : InjectiveResolution F) (g : SingleObj.star G ⟶ SingleObj.star G)
    (n : ℕ) : (((onG G Γ).rightDerived n).obj F).map g ≫ (comp Γ I n).hom =
      (comp Γ I n).hom ≫ (Γ.rightDerived n).map (F.map g) := by
  have h1 := (I.isoRightDerivedObj (onG G Γ) n).hom.naturality g
  have h2 := hIso_act (((onG G Γ).mapHomologicalComplex _).obj I.cocomplex) g n
  have h3 := InjectiveResolution.isoRightDerivedObj_inv_naturality (F.map g) (under I) (under I)
    (actC I.cocomplex g) (by rw [under_ι]; exact ((I.ι.f 0).naturality g).symm) Γ n
  exact glue h1 h2 h3

private noncomputable def total (n : ℕ) : (onG G Γ).rightDerived n ≅ onG G (Γ.rightDerived n) :=
  NatIso.ofComponents
    (fun F => NatIso.ofComponents (fun _ => comp Γ (injectiveResolution F) n)
      (fun g => comp_act Γ (injectiveResolution F) g n))
    (fun f => by
      ext j
      exact comp_nat Γ f _ _ n)

end
end EquivRGamma

open EquivRGamma CategoryTheory OMA.S_mo_68839_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_68839_c2.main := by
  intro G _ C D _ _ _ _ _ Γ _
  exact ⟨fun F I J => ⟨(onG G Γ).mapHomotopyEquiv (I.homotopyEquiv J)⟩,
    fun F I => ⟨under I, ⟨CategoryTheory.Iso.refl _⟩⟩, enough, fun n => ⟨total Γ n⟩⟩
