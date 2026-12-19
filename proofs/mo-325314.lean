import OMAStatements.S_mo_325314

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

namespace W47_325314

universe u

noncomputable section

abbrev kk : Type u := ULift.{u} ℚ
def AA : CommRingCat.{u} := CommRingCat.of (Polynomial kk.{u})

instance AA_dom : IsDomain ↑AA.{u} := inferInstanceAs (IsDomain (Polynomial kk))
instance AA_alg : Algebra kk.{u} ↑AA.{u} := inferInstanceAs (Algebra kk (Polynomial kk))
instance AA_algR : Algebra ↑AA.{u} (RatFunc kk.{u}) :=
  inferInstanceAs (Algebra (Polynomial kk) (RatFunc kk))
instance AA_frac : IsFractionRing ↑AA.{u} (RatFunc kk.{u}) :=
  inferInstanceAs (IsFractionRing (Polynomial kk) (RatFunc kk))

abbrev XX : Scheme.{u} := Spec AA.{u}

lemma gen_mem (U : XX.{u}.Opens) (hU : (U : Set XX).Nonempty) : genericPoint XX.{u} ∈ U :=
  ((genericPoint_spec XX).mem_open_set_iff U.isOpen).mpr (by simpa using hU)

def φ : XX.{u}.functionField ≃ₐ[AA.{u}] RatFunc kk.{u} :=
  IsLocalization.algEquiv (nonZeroDivisors AA) _ _

def φc : XX.{u}.functionField ⟶ CommRingCat.of (RatFunc kk.{u}) :=
  CommRingCat.ofHom φ.toRingHom

def φci : CommRingCat.of (RatFunc kk.{u}) ⟶ XX.{u}.functionField :=
  CommRingCat.ofHom φ.symm.toRingHom

lemma φc_φci : φc.{u} ≫ φci = 𝟙 _ := by
  ext x
  change φ.symm (φ x) = x
  exact φ.symm_apply_apply x

lemma φci_φc : φci.{u} ≫ φc = 𝟙 _ := by
  ext x
  change φ (φ.symm x) = x
  exact φ.apply_symm_apply x

lemma gen_mem' (U : XX.{u}.Opens) (hU : OMA.S_mo_325314.nonemptyOpens XX U) :
    genericPoint XX.{u} ∈ U := gen_mem U hU

def fns : OMA.S_mo_325314.sections XX.{u} ⟶
    (Functor.const (OMA.S_mo_325314.nonemptyOpens XX.{u}).FullSubcategoryᵒᵖ).obj
      (CommRingCat.of (RatFunc kk.{u})) where
  app U := XX.presheaf.germ U.unop.obj (genericPoint XX) (gen_mem' _ U.unop.property) ≫ φc
  naturality U V f := by
    simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.comp_id]
    have h := XX.presheaf.germ_res f.unop.hom (genericPoint XX) (gen_mem' _ V.unop.property)
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ φc) h)

def sCo (s : Cocone (OMA.S_mo_325314.sections XX.{u})) :
    Cocone ((OpenNhds.inclusion (genericPoint XX.{u})).op ⋙ XX.{u}.presheaf) where
  pt := s.pt
  ι :=
    { app := fun V => s.ι.app (op ⟨V.unop.1, ⟨_, V.unop.2⟩⟩)
      naturality := fun V W g => by
        have h := s.ι.naturality
          (X := op ⟨V.unop.1, ⟨_, V.unop.2⟩⟩) (Y := op ⟨W.unop.1, ⟨_, W.unop.2⟩⟩)
          (ObjectProperty.homMk ((OpenNhds.inclusion _).map g.unop)).op
        exact h }

def descS (s : Cocone (OMA.S_mo_325314.sections XX.{u})) : XX.{u}.functionField ⟶ s.pt :=
  colimit.desc _ (sCo s)

lemma germ_descS (s : Cocone (OMA.S_mo_325314.sections XX.{u})) (U : XX.{u}.Opens)
    (h : genericPoint XX.{u} ∈ U) :
    XX.presheaf.germ U (genericPoint XX) h ≫ descS s = s.ι.app (op ⟨U, ⟨_, h⟩⟩) :=
  colimit.ι_desc _ _

def isColim : IsColimit (⟨CommRingCat.of (RatFunc kk.{u}), fns⟩ :
    Cocone (OMA.S_mo_325314.sections XX.{u})) where
  desc s := φci ≫ descS s
  fac s U := by
    change (XX.presheaf.germ _ _ _ ≫ φc) ≫ φci ≫ descS s = _
    rw [Category.assoc, ← Category.assoc φc, φc_φci, Category.id_comp, germ_descS]
  uniq s m hm := by
    have key : φc ≫ m = descS s := by
      apply XX.presheaf.stalk_hom_ext
      intro U hU
      rw [← Category.assoc, germ_descS]
      exact hm (op ⟨U, ⟨_, hU⟩⟩)
    rw [← key, ← Category.assoc, φci_φc, Category.id_comp]

def gk : CommRingCat.of kk.{u} ⟶ AA.{u} :=
  (CommRingCat.ofHom (algebraMap kk.{u} ↑AA.{u}) : CommRingCat.of kk ⟶ CommRingCat.of ↑AA)

def xA : ↑AA.{u} := (Polynomial.X : Polynomial kk.{u})

def toBaseN : XX.{u} ⟶ Spec (CommRingCat.of kk.{u}) := Spec.map gk

lemma topNE : ((⊤ : XX.{u}.Opens) : Set XX.{u}).Nonempty := ⟨genericPoint XX, Set.mem_univ _⟩

lemma topNE' : OMA.S_mo_325314.nonemptyOpens XX.{u} ⊤ := topNE

lemma germ_inv (p : ↑AA.{u}) (h : genericPoint XX.{u} ∈ (⊤ : XX.{u}.Opens)) :
    (XX.presheaf.germ ⊤ (genericPoint XX) h).hom ((Scheme.ΓSpecIso AA).inv.hom p) =
      algebraMap ↑AA.{u} XX.{u}.functionField p := rfl

lemma φ_alg (p : ↑AA.{u}) : φ (algebraMap ↑AA.{u} XX.{u}.functionField p) =
    algebraMap ↑AA (RatFunc kk.{u}) p := φ.commutes p

lemma baseCommN : (Scheme.ΓSpecIso (CommRingCat.of kk.{u})).inv ≫ toBaseN.appTop ≫
    fns.app (op ⟨⊤, topNE'⟩) = CommRingCat.ofHom (algebraMap kk.{u} (RatFunc kk.{u})) := by
  change (Scheme.ΓSpecIso (CommRingCat.of kk)).inv ≫ (Spec.map gk).appTop ≫
    (XX.presheaf.germ ⊤ (genericPoint XX) (gen_mem ⊤ topNE) ≫ φc) = _
  rw [← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality]
  ext a
  change φ ((XX.presheaf.germ ⊤ (genericPoint XX) (gen_mem ⊤ topNE)).hom
    ((Scheme.ΓSpecIso AA).inv.hom (algebraMap kk.{u} ↑AA.{u} a))) = _
  rw [germ_inv, φ_alg]
  change algebraMap (Polynomial kk) (RatFunc kk) (Polynomial.C a) = _
  rw [RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]
  rfl

def Nmodel : OMA.S_mo_325314.Model kk.{u} (RatFunc kk.{u}) where
  scheme := XX
  toBase := toBaseN
  topNonempty := topNE
  functions := fns
  isColimit := isColim
  baseComm := baseCommN

lemma leg_X : (Nmodel.{u}.leg ⊤ topNE).hom
    ((Scheme.ΓSpecIso AA.{u}).inv.hom xA) = RatFunc.X := by
  change φ ((XX.presheaf.germ ⊤ (genericPoint XX) (gen_mem ⊤ topNE)).hom
    ((Scheme.ΓSpecIso AA).inv.hom xA)) = _
  rw [germ_inv, φ_alg]
  exact RatFunc.algebraMap_X

def V0 : ValuationSubring (RatFunc kk.{u}) :=
  (@RatFunc.inftyValuation kk.{u} _ (Classical.decEq _)).valuationSubring

lemma X_not_mem : RatFunc.X ∉ V0.{u} := by
  intro h
  have h' : @RatFunc.inftyValuation kk.{u} _ (Classical.decEq _) RatFunc.X ≤ 1 := h
  rw [RatFunc.inftyValuation.X, ← WithZero.exp_zero, WithZero.exp_le_exp] at h'
  omega

lemma const_mem (a : kk.{u}) : algebraMap kk.{u} (RatFunc kk.{u}) a ∈ V0.{u} := by
  by_cases ha : a = 0
  · rw [ha, map_zero]
    exact V0.zero_mem
  · change @RatFunc.inftyValuation kk.{u} _ (Classical.decEq _) _ ≤ 1
    rw [RatFunc.algebraMap_eq_C, @RatFunc.inftyValuation.C kk.{u} _ (Classical.decEq _) _ ha]

def v0 : OMA.S_mo_325314.RelativeValuation kk.{u} (RatFunc kk.{u}) := ⟨V0, const_mem⟩

lemma no_respect (M : OMA.S_mo_325314.Model kk.{u} (RatFunc kk.{u}))
    (hM : OMA.S_mo_325314.RealizesZR M) (f : M.scheme ⟶ Nmodel.{u}.scheme)
    (hf : OMA.S_mo_325314.RespectsModel M Nmodel f) : False := by
  let _ := OMA.S_mo_325314.zrTopology kk.{u} (RatFunc kk.{u})
  obtain ⟨e, he⟩ := hM
  obtain ⟨i, hi⟩ := he v0
  obtain ⟨-, hf2⟩ := hf
  obtain ⟨hV, hfV⟩ := hf2 ⊤ topNE
  have hm : e.symm v0 ∈ f ⁻¹ᵁ ⊤ := by simp
  have h1 := hi (f ⁻¹ᵁ ⊤) hm
  have key : ∀ t, (M.leg (f ⁻¹ᵁ ⊤) hV).hom t ∈ V0 := by
    intro t
    rw [h1]
    exact (i.hom.hom ((M.scheme.presheaf.germ _ _ hm).hom t)).2
  have h2 := congrArg (fun g => g.hom ((Scheme.ΓSpecIso AA.{u}).inv.hom xA)) hfV
  simp only at h2
  rw [leg_X] at h2
  have h3 := key ((f.app ⊤).hom ((Scheme.ΓSpecIso AA.{u}).inv.hom xA))
  have h4 : (M.leg (f ⁻¹ᵁ ⊤) hV).hom ((f.app ⊤).hom ((Scheme.ΓSpecIso AA.{u}).inv.hom xA)) =
    RatFunc.X := h2
  rw [h4] at h3
  exact X_not_mem h3


end

end W47_325314

theorem W47_325314.essft : Algebra.EssFiniteType W47_325314.kk.{u} (RatFunc W47_325314.kk.{u}) := by
  haveI : Algebra.EssFiniteType W47_325314.kk.{u} (Polynomial W47_325314.kk.{u}) := inferInstance
  haveI : Algebra.EssFiniteType (Polynomial W47_325314.kk.{u}) (RatFunc W47_325314.kk.{u}) :=
    Algebra.EssFiniteType.of_isLocalization _ (nonZeroDivisors (Polynomial W47_325314.kk.{u}))
  exact Algebra.EssFiniteType.comp W47_325314.kk.{u} (Polynomial W47_325314.kk.{u}) _

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_325314.main) := by
  intro h
  obtain ⟨M, hM, hU⟩ := @h W47_325314.kk (RatFunc W47_325314.kk) _ _ _ W47_325314.essft
  obtain ⟨f, hf, -⟩ := hU W47_325314.Nmodel
  exact W47_325314.no_respect M hM f hf
