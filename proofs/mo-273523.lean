import OMAStatements.S_mo_273523
import Mathlib

namespace OMA.W3008

open AlgebraicGeometry

/-- Extension of a derivation along a formally etale extension of fields. -/
noncomputable def extDer {K L : Type} [Field K] [Field L] [Algebra ℂ K] [Algebra ℂ L]
    [Algebra K L] [IsScalarTower ℂ K L] [Algebra.FormallyEtale K L]
    (D : Derivation ℂ K K) : Derivation ℂ L L :=
  (LinearMap.liftBaseChange L ((Algebra.linearMap K L) ∘ₗ D.liftKaehlerDifferential) ∘ₗ
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale ℂ K L).symm.toLinearMap).compDer
    (KaehlerDifferential.D ℂ L)

lemma extDer_algebraMap {K L : Type} [Field K] [Field L] [Algebra ℂ K] [Algebra ℂ L]
    [Algebra K L] [IsScalarTower ℂ K L] [Algebra.FormallyEtale K L]
    (D : Derivation ℂ K K) (y : K) :
    extDer D (algebraMap K L y) = algebraMap K L (D y) := by
  change (LinearMap.liftBaseChange L ((Algebra.linearMap K L) ∘ₗ D.liftKaehlerDifferential))
    ((KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale ℂ K L).symm
      (KaehlerDifferential.D ℂ L (algebraMap K L y))) = _
  rw [KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap,
    LinearMap.liftBaseChange_tmul, one_smul]
  simp [Derivation.liftKaehlerDifferential_comp_D]

lemma main_aux {K L : Type} [Field K] [Field L] [Algebra ℂ K] [Algebra ℂ L]
    [Algebra K L] [IsScalarTower ℂ K L] [Module.Finite K L]
    (t : Fin 3 → K) (D : Fin 3 → Derivation ℂ K K)
    (ht : IsTranscendenceBasis ℂ t) (hD : ∀ i j, D i (t j) = if i = j then 1 else 0)
    (a : K) (ha : a ≠ 0) (hreg : OMA.S_mo_273523.IsRegular D 1 a) :
    OMA.S_mo_273523.HasNonnegativeKodairaDimension L := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  have : Algebra.IsSeparable K L := Algebra.IsAlgebraic.isSeparable_of_perfectField
  have : Algebra.FormallyEtale K L := Algebra.FormallyEtale.of_isSeparable K L
  refine ⟨3, algebraMap K L ∘ t, fun i => extDer (D i), ht.algebraMap_comp, ?_, 1, one_pos,
    algebraMap K L a, ?_, ?_⟩
  · intro i j
    simp only [Function.comp_apply, extDer_algebraMap, hD i j]
    split_ifs <;> simp
  · exact (map_ne_zero _).mpr ha
  · intro V hV
    let W : ValuationSubring K := V.comap (algebraMap K L)
    have hW : ∀ c : ℂ, algebraMap ℂ K c ∈ W := by
      intro c
      change algebraMap K L (algebraMap ℂ K c) ∈ V
      rw [← IsScalarTower.algebraMap_apply]
      exact hV c
    have h := hreg W hW
    clear hreg ha
    unfold OMA.S_mo_273523.regularCoefficients at h ⊢
    induction h using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨x, rfl⟩ := hx
      apply Submodule.subset_span
      refine ⟨fun k j => ⟨algebraMap K L (x k j), (x k j).2⟩, ?_⟩
      simp only [map_prod]
      refine Finset.prod_congr rfl (fun k _ => ?_)
      refine Eq.trans ?_ (RingHom.map_det (algebraMap K L) _).symm
      congr 1
      ext i j
      simp only [extDer_algebraMap]
      rfl
    | zero => simp
    | add x y _ _ hx hy =>
      rw [map_add]
      exact add_mem hx hy
    | smul w x _ hx =>
      have : algebraMap K L (w • x) =
          (⟨algebraMap K L (w : K), w.2⟩ : V) • algebraMap K L x := by
        rw [Algebra.smul_def, Algebra.smul_def, map_mul]
        rfl
      rw [this]
      exact Submodule.smul_mem _ _ hx

end OMA.W3008

open AlgebraicGeometry in
theorem OMA.solution : type_of% @OMA.S_mo_273523.main := by
  intro X Y _ _ sX sY φ _ _ _ _ _ _ hT hdom _
  let := OMA.S_mo_273523.functionFieldAlgebra sX
  let := OMA.S_mo_273523.functionFieldAlgebra sY
  obtain ⟨t, D, ht, hD, a, ha0, hreg, -⟩ := hT
  obtain ⟨f, -, hfin⟩ := hdom
  let : Algebra Y.functionField X.functionField := f.toRingHom.toAlgebra
  have : IsScalarTower ℂ Y.functionField X.functionField :=
    IsScalarTower.of_algebraMap_eq (fun c => (f.commutes c).symm)
  have : Module.Finite Y.functionField X.functionField := hfin
  exact OMA.W3008.main_aux t D ht hD a ha0 hreg
