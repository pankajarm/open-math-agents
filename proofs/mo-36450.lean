import OMAStatements.S_mo_36450
import Mathlib

namespace OMA.W2650

open CategoryTheory CategoryTheory.MonoidalCategory Representation

variable {k G H : Type} [CommRing k] [Group G] [Group H] (φ : G →* H)
  (U : Rep k H) (W : Rep k G)

noncomputable def tc (u : U) : TensorProduct k (MonoidAlgebra k H) W →ₗ[k]
    IndV φ (Rep.res φ U ⊗ W).ρ :=
  TensorProduct.lift ((Finsupp.lift _ k H
    (fun h => IndV.mk φ (Rep.res φ U ⊗ W).ρ h ∘ₗ TensorProduct.mk k U W (U.ρ h u))) ∘ₗ
      (MonoidAlgebra.coeffLinearEquiv k).toLinearMap)

lemma tc_single (u : U) (h : H) (w : W) :
    tc φ U W u (TensorProduct.tmul k (MonoidAlgebra.single h 1) w) =
      IndV.mk φ (Rep.res φ U ⊗ W).ρ h (TensorProduct.tmul k (U.ρ h u) w) := by
  simp [tc]


lemma tc_inv (u : U) (g : G) :
    tc φ U W u ∘ₗ (Representation.tprod ((leftRegular k H).comp φ) W.ρ g) = tc φ U W u := by
  ext h w
  simp only [TensorProduct.AlgebraTensorModule.curry_apply, LinearMap.coe_comp,
    Function.comp_apply, MonoidAlgebra.lsingle_apply, TensorProduct.curry_apply,
    LinearMap.coe_restrictScalars, Representation.tprod_apply, TensorProduct.map_tmul,
    MonoidHom.comp_apply]
  rw [show (leftRegular k H) (φ g) (MonoidAlgebra.single h (1:k)) = MonoidAlgebra.single (φ g * h) 1 by
    simp [Representation.ofMulAction_single]]
  rw [tc_single, tc_single]
  have := Coinvariants.mk_inv_tmul ((leftRegular k H).comp φ) (Rep.res φ U ⊗ W).ρ
    (MonoidAlgebra.single (φ g * h) (1:k)) (TensorProduct.tmul k (U.ρ h u) w) g
  simp only [IndV.mk, LinearMap.coe_comp, Function.comp_apply, TensorProduct.mk_apply]
  simpa [Representation.ofMulAction_single] using this.symm

noncomputable def fwdL : TensorProduct k U (IndV φ W.ρ) →ₗ[k] IndV φ (Rep.res φ U ⊗ W).ρ :=
  TensorProduct.lift
    { toFun := fun u => Coinvariants.lift _ (tc φ U W u) (tc_inv φ U W u)
      map_add' := fun u v => by
        ext h w
        simp [tc, TensorProduct.tmul_add, map_add]
      map_smul' := fun c u => by
        ext h w
        simp [tc, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, map_smul] }

lemma fwdL_mk (u : U) (h : H) (w : W) :
    fwdL φ U W (TensorProduct.tmul k u (IndV.mk φ W.ρ h w)) =
      IndV.mk φ (Rep.res φ U ⊗ W).ρ h (TensorProduct.tmul k (U.ρ h u) w) := by
  simp only [fwdL, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk]
  exact tc_single φ U W u h w


noncomputable def fwd : (U ⊗ Rep.ind φ W) ⟶ Rep.ind φ (Rep.res φ U ⊗ W) :=
  ConcreteCategory.ofHom (C := Rep k H) ⟨fwdL φ U W, fun g => by
    refine TensorProduct.ext (LinearMap.ext fun u => IndV.hom_ext φ W.ρ fun h => LinearMap.ext fun w => ?_)
    change fwdL φ U W ((U ⊗ Rep.ind φ W).ρ g (TensorProduct.tmul k u (IndV.mk φ W.ρ h w))) =
      (Representation.ind φ (Rep.res φ U ⊗ W).ρ) g
        (fwdL φ U W (TensorProduct.tmul k u (IndV.mk φ W.ρ h w)))
    have e1 : (U ⊗ Rep.ind φ W).ρ g (TensorProduct.tmul k u (IndV.mk φ W.ρ h w)) =
        TensorProduct.tmul k (U.ρ g u) (IndV.mk φ W.ρ (h * g⁻¹) w) := by
      have := Representation.ind_mk φ W.ρ g h w
      rw [Rep.tensor_ρ, Representation.tprod_apply, TensorProduct.map_tmul]
      exact congrArg _ this
    rw [e1, fwdL_mk, fwdL_mk, Representation.ind_mk]
    simp⟩

lemma fwd_mk (u : U) (h : H) (w : W) :
    (fwd φ U W).hom (TensorProduct.tmul k u (IndV.mk φ W.ρ h w)) =
      IndV.mk φ (Rep.res φ U ⊗ W).ρ h (TensorProduct.tmul k (U.ρ h u) w) :=
  fwdL_mk φ U W u h w

noncomputable def bwd0 : (Rep.res φ U ⊗ W) ⟶ Rep.res φ (U ⊗ Rep.ind φ W) :=
  ConcreteCategory.ofHom (C := Rep k G) ⟨TensorProduct.map LinearMap.id (IndV.mk φ W.ρ 1), fun g => by
    refine TensorProduct.ext' fun u w => ?_
    have h1 := Representation.ind_mk φ W.ρ (φ g) 1 (W.ρ g w)
    have h2 := Coinvariants.mk_inv_tmul ((leftRegular k H).comp φ) W.ρ
      (MonoidAlgebra.single (1:H) (1:k)) w g
    simp [Representation.ofMulAction_single] at h1 h2 ⊢
    rw [← h2]⟩

noncomputable def bwd : Rep.ind φ (Rep.res φ U ⊗ W) ⟶ (U ⊗ Rep.ind φ W) :=
  (Rep.indResHomEquiv φ (Rep.res φ U ⊗ W) (U ⊗ Rep.ind φ W)).symm (bwd0 φ U W)

lemma bwd_mk (u : U) (h : H) (w : W) :
    (bwd φ U W).hom (IndV.mk φ (Rep.res φ U ⊗ W).ρ h (TensorProduct.tmul k u w)) =
      TensorProduct.tmul k (U.ρ h⁻¹ u) (IndV.mk φ W.ρ h w) := by
  simp [bwd, bwd0]


noncomputable def projIso : (U ⊗ Rep.ind φ W) ≅ Rep.ind φ (Rep.res φ U ⊗ W) where
  hom := fwd φ U W
  inv := bwd φ U W
  hom_inv_id := by
    have key : (bwd φ U W).hom.toLinearMap ∘ₗ (fwd φ U W).hom.toLinearMap = LinearMap.id :=
      TensorProduct.ext (LinearMap.ext fun u => IndV.hom_ext φ W.ρ fun h => LinearMap.ext fun w => by
        change (bwd φ U W).hom ((fwd φ U W).hom (TensorProduct.tmul k u (IndV.mk φ W.ρ h w))) =
          TensorProduct.tmul k u (IndV.mk φ W.ρ h w)
        rw [fwd_mk, bwd_mk]
        simp)
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    exact LinearMap.congr_fun key x
  inv_hom_id := by
    have key : (fwd φ U W).hom.toLinearMap ∘ₗ (bwd φ U W).hom.toLinearMap = LinearMap.id :=
      IndV.hom_ext φ _ fun h => TensorProduct.ext' fun u w => by
        change (fwd φ U W).hom ((bwd φ U W).hom (IndV.mk φ (Rep.res φ U ⊗ W).ρ h
          (TensorProduct.tmul k u w))) = IndV.mk φ (Rep.res φ U ⊗ W).ρ h (TensorProduct.tmul k u w)
        rw [bwd_mk, fwd_mk]
        simp
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    exact LinearMap.congr_fun key x

lemma tr_mk {k H : Type} [CommRing k] [Group H] (S : Subgroup H) [S.FiniteIndex]
    [DecidableRel (QuotientGroup.rightRel S)] (M : Rep k H) (h : H) (m : M) :
    ((Rep.indCoindIso (Rep.res S.subtype M)).hom ≫
      (Rep.coindResAdjunction k S).counit.app M).hom
        (IndV.mk S.subtype (Rep.res S.subtype M).ρ h m) = M.ρ h⁻¹ m := by
  rw [Rep.coindResAdjunction_counit_app, Iso.hom_inv_id_assoc]
  simp [Rep.indResAdjunction, Rep.indResHomEquiv]


lemma part2 {k H : Type} [CommRing k] [Group H] (S : Subgroup H) [S.FiniteIndex]
    [DecidableRel (QuotientGroup.rightRel S)] (U W : Rep k H) :
    U ◁ ((Rep.indCoindIso (Rep.res S.subtype W)).hom ≫
        (Rep.coindResAdjunction k S).counit.app W) =
      (projIso S.subtype U (Rep.res S.subtype W)).hom ≫
        ((Rep.indCoindIso (Rep.res S.subtype (U ⊗ W))).hom ≫
        (Rep.coindResAdjunction k S).counit.app (U ⊗ W)) := by
  have key : (U ◁ ((Rep.indCoindIso (Rep.res S.subtype W)).hom ≫
        (Rep.coindResAdjunction k S).counit.app W)).hom.toLinearMap =
      ((projIso S.subtype U (Rep.res S.subtype W)).hom ≫
        ((Rep.indCoindIso (Rep.res S.subtype (U ⊗ W))).hom ≫
        (Rep.coindResAdjunction k S).counit.app (U ⊗ W))).hom.toLinearMap :=
    TensorProduct.ext (LinearMap.ext fun u => IndV.hom_ext S.subtype _ fun h => LinearMap.ext fun w => by
      change (U ◁ ((Rep.indCoindIso (Rep.res S.subtype W)).hom ≫
        (Rep.coindResAdjunction k S).counit.app W)).hom
          (TensorProduct.tmul k u (IndV.mk S.subtype (Rep.res S.subtype W).ρ h w)) =
        ((Rep.indCoindIso (Rep.res S.subtype (U ⊗ W))).hom ≫
          (Rep.coindResAdjunction k S).counit.app (U ⊗ W)).hom
          ((fwd S.subtype U (Rep.res S.subtype W)).hom
            (TensorProduct.tmul k u (IndV.mk S.subtype (Rep.res S.subtype W).ρ h w)))
      rw [fwd_mk]
      have e2 := tr_mk S (U ⊗ W) h (TensorProduct.tmul k (U.ρ h u) w)
      have e1 := tr_mk S W h w
      rw [Rep.hom_whiskerLeft]
      have e3 : (U ⊗ W).ρ h⁻¹ (TensorProduct.tmul k (U.ρ h u) w) =
          TensorProduct.tmul k u (W.ρ h⁻¹ w) := by
        rw [Rep.tensor_ρ, Representation.tprod_apply, TensorProduct.map_tmul]
        simp only [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
      refine Eq.trans ?_ (e2.trans e3).symm
      exact congrArg (TensorProduct.tmul k u) e1)
  refine ConcreteCategory.hom_ext _ _ fun x => ?_
  exact LinearMap.congr_fun key x

lemma part3a {k H : Type} [CommRing k] [Group H] (S : Subgroup H) [Fintype (H ⧸ S)]
    (s : H ⧸ S → H) (hs : ∀ q : H ⧸ S, QuotientGroup.mk (s q) = q)
    (W : Rep k H) (u : W) (hu : u ∈ (Rep.res S.subtype W).ρ.invariants) :
    (∑ q : H ⧸ S, W.ρ (s q) u) ∈ W.ρ.invariants := by
  intro h
  rw [map_sum]
  have hterm : ∀ q : H ⧸ S, W.ρ h (W.ρ (s q) u) = W.ρ (s (h • q)) u := by
    intro q
    have hmem : (s (h • q))⁻¹ * (h * s q) ∈ S := by
      rw [← QuotientGroup.eq, hs]
      conv_lhs => rw [← hs q]
      rfl
    have hinv := hu ⟨_, hmem⟩
    have : W.ρ ((s (h • q))⁻¹ * (h * s q)) u = u := hinv
    rw [← Module.End.mul_apply, ← map_mul]
    conv_rhs => rw [← this]
    rw [← Module.End.mul_apply, ← map_mul]
    congr 2
    group
  rw [Finset.sum_congr rfl fun q _ => hterm q]
  exact Fintype.sum_equiv (MulAction.toPerm h) _ _ fun q => rfl

end OMA.W2650

open CategoryTheory CategoryTheory.MonoidalCategory in
theorem OMA.solution : type_of% @OMA.S_mo_36450.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro k G H _ _ _ φ U W
    exact ⟨OMA.W2650.projIso φ U W, fun u h w => OMA.W2650.fwd_mk φ U W u h w⟩
  · intro k H _ _ S _ _ U W
    intro tr
    refine ⟨OMA.W2650.projIso S.subtype U (Rep.res S.subtype W), ?_, ?_⟩
    · exact OMA.W2650.part2 S U W
    · intro n
      rw [← Functor.map_comp]
      exact congrArg _ (OMA.W2650.part2 S U W)
  · intro k H _ _ S _ s hs U W u hu v hv
    have h1 := OMA.W2650.part3a S s hs W u hu
    have heq : TensorProduct.tmul k (∑ q : H ⧸ S, W.ρ (s q) u) v =
        ∑ q : H ⧸ S, (W ⊗ U).ρ (s q) (TensorProduct.tmul k u v) := by
      rw [TensorProduct.sum_tmul]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Rep.tensor_ρ, Representation.tprod_apply, TensorProduct.map_tmul, hv (s q)]
    refine ⟨heq, ?_⟩
    rw [← heq]
    intro h
    rw [Rep.tensor_ρ, Representation.tprod_apply, TensorProduct.map_tmul, hv h, h1 h]
