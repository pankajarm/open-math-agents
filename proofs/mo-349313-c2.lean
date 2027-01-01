import OMAStatements.S_mo_349313_c2
import Mathlib

namespace W4e349313
open OMA.S_mo_349313_c2 CategoryTheory

section alg
variable (K : Type) [Field K] {V A : Type} [Fintype V] [DecidableEq V] {Q : Quiv V A}
  {R : Set (List A →₀ ℤ)}

noncomputable def gen (Q : Quiv V A) (R : Set (List A →₀ ℤ)) (z : V ⊕ A) : QAlg K Q R :=
  RingQuot.mkAlgHom K (Rel K Q R) (FreeAlgebra.ι K z)

lemma rel_eq {a b : FreeAlgebra K (V ⊕ A)} (h : Rel K Q R a b) :
    RingQuot.mkAlgHom K (Rel K Q R) a = RingQuot.mkAlgHom K (Rel K Q R) b :=
  RingQuot.mkAlgHom_rel K h

/-- Images of the generators under a reversal. -/
noncomputable def tar (s : Reversal Q R) : V ⊕ A → (QAlg K Q R)ᵐᵒᵖ
  | Sum.inl v => MulOpposite.op (gen K Q R (Sum.inl (s.onV v)))
  | Sum.inr a => MulOpposite.op (gen K Q R (Sum.inr (s.onA a)))

lemma path_op (s : Reversal Q R) (p : List A) :
    (p.map fun a => tar K s (Sum.inr a)).prod =
      MulOpposite.op (((p.map s.onA).reverse.map fun a => gen K Q R (Sum.inr a)).prod) := by
  induction p with
  | nil => simp
  | cons a p ih =>
    rw [List.map_cons, List.prod_cons, ih]
    simp [tar]

lemma path_mk (p : List A) :
    RingQuot.mkAlgHom K (Rel K Q R) (p.map fun a => FreeAlgebra.ι K (Sum.inr a)).prod =
      (p.map fun a => gen K Q R (Sum.inr a)).prod := by
  rw [map_list_prod, List.map_map]; rfl

noncomputable def f (s : Reversal Q R) : QAlg K Q R →ₐ[K] (QAlg K Q R)ᵐᵒᵖ :=
  RingQuot.liftAlgHom K ⟨FreeAlgebra.lift K (tar K s), by
    intro x y h
    induction h with
    | one =>
      have := rel_eq K (Rel.one (K := K) (Q := Q) (R := R))
      rw [map_sum, map_one] at this
      rw [map_sum, map_one]
      simp only [FreeAlgebra.lift_ι_apply, tar]
      rw [← Finset.op_sum, ← MulOpposite.op_one, ← this]
      congr 1
      exact Equiv.sum_comp s.onV fun v => gen K Q R (Sum.inl v)
    | idem v w =>
      have := rel_eq K (Rel.idem (K := K) (Q := Q) (R := R) (s.onV w) (s.onV v))
      rw [map_mul] at this
      rw [map_mul]
      simp only [FreeAlgebra.lift_ι_apply, tar]
      rw [← MulOpposite.op_mul]
      refine (congrArg MulOpposite.op this).trans ?_
      by_cases h : v = w
      · subst h; simp [tar, gen]
      · rw [if_neg h, if_neg fun e => h (s.onV.injective e).symm]; simp
    | left a =>
      have := rel_eq K (Rel.right (K := K) (Q := Q) (R := R) (s.onA a))
      rw [map_mul, s.tgt_onA] at this
      rw [map_mul]
      simp only [FreeAlgebra.lift_ι_apply, tar]
      exact congrArg MulOpposite.op this
    | right a =>
      have := rel_eq K (Rel.left (K := K) (Q := Q) (R := R) (s.onA a))
      rw [map_mul, s.src_onA] at this
      rw [map_mul]
      simp only [FreeAlgebra.lift_ι_apply, tar]
      exact congrArg MulOpposite.op this
    | rel r hr =>
      have := rel_eq K (Rel.rel (K := K) (Q := Q) _ ((s.rel_iff r).1 hr))
      rw [map_zero, Finsupp.sum_mapDomain_index (by simp) (by intros; push_cast; rw [add_smul]),
        map_finsuppSum] at this
      rw [map_zero, map_finsuppSum, ← MulOpposite.op_zero, ← this]
      simp only [Finsupp.sum]
      rw [Finset.op_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [map_smul, map_smul, path_mk, MulOpposite.op_smul, ← path_op, map_list_prod, List.map_map]
      congr 3
      funext a
      simp⟩

lemma f_gen (s : Reversal Q R) (z : V ⊕ A) : f K s (gen K Q R z) = tar K s z := by
  rw [f, gen, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]

/-- The inverse reversal. -/
def inv (s : Reversal Q R) : Reversal Q R where
  onV := s.onV.symm
  onA := s.onA.symm
  src_onA a := by rw [Equiv.eq_symm_apply, ← s.tgt_onA, Equiv.apply_symm_apply]
  tgt_onA a := by rw [Equiv.eq_symm_apply, ← s.src_onA, Equiv.apply_symm_apply]
  rel_iff r := by
    rw [s.rel_iff (r.mapDomain _), ← Finsupp.mapDomain_comp]
    have : ((fun p => (List.map s.onA p).reverse) ∘ fun p => (List.map s.onA.symm p).reverse) =
        (id : List A → List A) := by
      funext p; simp
    rw [this, Finsupp.mapDomain_id]

lemma f_inv (s t : Reversal Q R) (h1 : ∀ v, t.onV (s.onV v) = v) (h2 : ∀ a, t.onA (s.onA a) = a)
    (x : QAlg K Q R) : (f K t (f K s x).unop).unop = x := by
  let h : QAlg K Q R →ₐ[K] QAlg K Q R :=
    { toFun := fun x => (f K t (f K s x).unop).unop
      map_one' := by simp
      map_mul' := fun a b => by simp
      map_zero' := by simp
      map_add' := fun a b => by simp
      commutes' := fun r => by simp }
  have : h = AlgHom.id K _ := by
    apply RingQuot.ringQuot_ext' K
    apply FreeAlgebra.hom_ext
    funext z
    change (f K t (f K s (gen K Q R z)).unop).unop = gen K Q R z
    rw [f_gen]
    rcases z with v | a
    · simp only [tar, MulOpposite.unop_op]; rw [f_gen]; simp [tar, h1]
    · simp only [tar, MulOpposite.unop_op]; rw [f_gen]; simp [tar, h2]
  exact DFunLike.congr_fun this x

noncomputable def equ (s : Reversal Q R) : QAlg K Q R ≃ₐ[K] (QAlg K Q R)ᵐᵒᵖ :=
  AlgEquiv.ofBijective (f K s) (by
    constructor
    · intro a b h
      rw [← f_inv K s (inv s) (fun v => s.onV.symm_apply_apply v) (fun a => s.onA.symm_apply_apply a) a, h,
        f_inv K s (inv s) (fun v => s.onV.symm_apply_apply v) (fun a => s.onA.symm_apply_apply a)]
    · intro y
      refine ⟨(f K (inv s) y.unop).unop, MulOpposite.unop_injective ?_⟩
      exact f_inv K (inv s) s (fun v => s.onV.apply_symm_apply v) (fun a => s.onA.apply_symm_apply a) y.unop)

end alg

section der
universe w₁ w₂ v₁ v₂ u₁ u₂
variable {C : Type u₁} [Category.{v₁} C] [Abelian C] [HasDerivedCategory.{w₁} C]
  {D : Type u₂} [Category.{v₂} D] [Abelian D] [HasDerivedCategory.{w₂} D]

/-- An equivalence of abelian categories induces an equivalence of derived categories. -/
lemma der_equiv (G : C ⥤ D) [G.Additive] [G.IsEquivalence] : G.mapDerivedCategory.IsEquivalence := by
  let c := ComplexShape.up ℤ
  have hE : (G.mapHomologicalComplex c).IsEquivalence := by
    have : G.asEquivalence.functor.PreservesZeroMorphisms := inferInstanceAs G.PreservesZeroMorphisms
    exact (G.asEquivalence.mapHomologicalComplex c).isEquivalence_functor
  let Φ := G.mapHomologicalComplexUpToQuasiIsoLocalizerMorphism c
  have hE' : Φ.functor.IsEquivalence := hE
  have : Φ.IsLocalizedEquivalence := by
    apply LocalizerMorphism.IsLocalizedEquivalence.of_equivalence
    intro X Y φ hφ
    let H := G.mapHomologicalComplex c
    let iX := H.objObjPreimageIso X
    let iY := H.objObjPreimageIso Y
    let g := H.preimage (iX.hom ≫ φ ≫ iY.inv)
    have hg : H.map g = iX.hom ≫ φ ≫ iY.inv := H.map_preimage _
    have hq : QuasiIso φ := hφ
    have hq2 : QuasiIso (H.map g) := by rw [hg]; infer_instance
    have hq3 : QuasiIso g := (HomologicalComplex.quasiIso_map_iff_of_preservesHomology g G).1 hq2
    have hm := MorphismProperty.map_mem_map (HomologicalComplex.quasiIso C c) H g hq3
    refine ((HomologicalComplex.quasiIso C c).map H).arrow_mk_iso_iff
      (Arrow.isoMk iX iY ?_) |>.1 hm
    change iX.hom ≫ φ = H.map g ≫ iY.hom
    rw [hg]; simp
  let _ : CatCommSq Φ.functor (DerivedCategory.Q (C := C)) (DerivedCategory.Q (C := D))
      G.mapDerivedCategory := ⟨G.mapDerivedCategoryFactors.symm⟩
  exact Φ.isEquivalence DerivedCategory.Q DerivedCategory.Q G.mapDerivedCategory

end der

end W4e349313

open W4e349313 OMA.S_mo_349313_c2 CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_349313_c2.main := by
  rintro V A _ _ Q R ⟨s⟩ K _
  refine ⟨⟨equ K s⟩, ?_⟩
  intro _ _
  let G := (ModuleCat.restrictScalarsEquivalenceOfRingEquiv.{0} (equ K s).symm.toRingEquiv).functor
  have : G.IsEquivalence := Equivalence.isEquivalence_functor _
  have : G.Additive := ModuleCat.restrictScalarsEquivalenceOfRingEquiv_additive _
  exact ⟨G.mapDerivedCategory, inferInstance, inferInstance, der_equiv G⟩
