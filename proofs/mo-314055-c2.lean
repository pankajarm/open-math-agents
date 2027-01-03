import OMAStatements.S_mo_314055_c2
import Mathlib

/-!
# Proof of `mo-314055-c2`

Credit: @pankajarm; question asked on MathOverflow by Rick Sternbach (MathOverflow 314055);
parent statement `statements/mo-314055.lean` and parent proof `proofs/mo-314055.lean` by
@jacklarmer (PR #174395; no shorter-proof records on main).

We generalize the Kähler-differential / formal-smoothness proof of @jacklarmer (PR #174395) from
`ℂ` to any algebraically closed field `k` of arbitrary characteristic to prove conjunct (2),
deduce conjunct (1) as the `k = ℂ` specialization, and prove conjunct (3) via the general
scheme-theoretic fact (EGA IV) that every étale or smooth morphism of schemes is flat and locally
of finite presentation, hence universally open and in particular Zariski open.
-/

open MvPolynomial TensorProduct AlgebraicGeometry CategoryTheory
open OMA.S_mo_314055_c2

namespace OMA.P_mo_314055_c2

private lemma isUnit_of_eval_ne_zero {k : Type} [Field k] [IsAlgClosed k]
    {σ : Type} [Finite σ] (p : MvPolynomial σ k)
    (h : ∀ x, eval x p ≠ 0) : IsUnit p := by
  by_contra hp
  obtain ⟨m, hm, hpm⟩ := exists_max_ideal_of_mem_nonunits hp
  obtain ⟨x, rfl⟩ := (isMaximal_iff_eq_vanishingIdeal_singleton).1 hm
  exact h x (hpm x rfl)

private lemma isOpenMap_comap {k : Type} [Field k]
    {σ τ : Type} [Fintype σ] [DecidableEq σ] [Finite τ] (e : σ ≃ τ)
    (F : σ → MvPolynomial τ k)
    (h : IsUnit (Matrix.of fun i j : σ => pderiv (e j) (F i)).det) :
    IsOpenMap (PrimeSpectrum.comap
      (aeval F : MvPolynomial σ k →ₐ[k] MvPolynomial τ k).toRingHom) := by
  let S := MvPolynomial σ k
  let T := MvPolynomial τ k
  let φ : S →ₐ[k] T := aeval F
  let : Algebra S T := φ.toRingHom.toAlgebra
  have : IsScalarTower k S T := IsScalarTower.of_algebraMap_eq fun r => (φ.commutes r).symm
  have hbij : Function.Bijective (KaehlerDifferential.mapBaseChange k S T) := by
    let b : Module.Basis σ T (T ⊗[S] Ω[S⁄k]) :=
      (KaehlerDifferential.mvPolynomialBasis k σ).baseChange T
    let b' : Module.Basis σ T Ω[T⁄k] :=
      (KaehlerDifferential.mvPolynomialBasis k τ).reindex e.symm
    have hM : LinearMap.toMatrix b b' (KaehlerDifferential.mapBaseChange k S T) =
        (Matrix.of fun i j : σ => pderiv (e j) (F i)).transpose := by
      refine Matrix.ext fun i j => ?_
      have hF : algebraMap S T (X j) = F j := by
        rw [RingHom.algebraMap_toAlgebra]; exact aeval_X F j
      have hD : KaehlerDifferential.mapBaseChange k S T
          (1 ⊗ₜ[S] KaehlerDifferential.D k S (X j)) = KaehlerDifferential.D k T (F j) := by
        rw [KaehlerDifferential.mapBaseChange_tmul, one_smul, KaehlerDifferential.map_D, hF]
      simp only [LinearMap.toMatrix_apply, b, b', Module.Basis.baseChange_apply,
        KaehlerDifferential.mvPolynomialBasis_apply, Module.Basis.repr_reindex_apply,
        Equiv.symm_symm, Matrix.transpose_apply, Matrix.of_apply]
      exact (congrArg (fun y => (KaehlerDifferential.mvPolynomialBasis k τ).repr y (e i)) hD).trans
        (KaehlerDifferential.mvPolynomialBasis_repr_apply k τ (F j) (e i))
    have hu : IsUnit (LinearMap.toMatrix b b' (KaehlerDifferential.mapBaseChange k S T)).det := by
      rw [hM, Matrix.det_transpose]; exact h
    exact (LinearEquiv.ofIsUnitDet hu).bijective
  have : Algebra.FormallySmooth S T := by
    rw [Algebra.formallySmooth_iff]
    constructor
    · have : Subsingleton Ω[T⁄S] := by
        refine ⟨fun x y => ?_⟩
        have key : ∀ z : Ω[T⁄S], z = 0 := by
          intro z
          obtain ⟨w, rfl⟩ := KaehlerDifferential.map_surjective k S T z
          obtain ⟨v, rfl⟩ := hbij.2 w
          exact (KaehlerDifferential.exact_mapBaseChange_map k S T _).2 ⟨v, rfl⟩
        rw [key x, key y]
      infer_instance
    · refine ⟨fun x y => ?_⟩
      have key : ∀ z : Algebra.H1Cotangent S T, z = 0 := by
        intro z
        have h1 : Algebra.H1Cotangent.δ k S T z = 0 := by
          apply hbij.1
          rw [map_zero]
          exact (Algebra.H1Cotangent.exact_δ_mapBaseChange k S T _).2 ⟨z, rfl⟩
        obtain ⟨w, rfl⟩ := (Algebra.H1Cotangent.exact_map_δ k S T z).1 h1
        have : Subsingleton (Algebra.H1Cotangent k T) :=
          Algebra.FormallySmooth.subsingleton_h1Cotangent
        rw [Subsingleton.elim w 0, map_zero]
      rw [key x, key y]
  have : Algebra.FinitePresentation S T :=
    Algebra.FinitePresentation.of_restrict_scalars_finitePresentation k S T
  have : Algebra.Smooth S T := ⟨inferInstance, inferInstance⟩
  exact PrimeSpectrum.isOpenMap_comap_of_hasGoingDown_of_finitePresentation

/-- The closed point of the prime spectrum attached to a point of affine space over `k`. -/
private noncomputable def pt {k : Type} [Field k] {n : ℕ} (x : Fin n → k) :
    PrimeSpectrum (MvPolynomial (Fin n) k) :=
  ⟨RingHom.ker (eval x), RingHom.ker_isPrime _⟩

private lemma pt_mem_zeroLocus {k : Type} [Field k] {n : ℕ} (x : Fin n → k)
    (S : Set (MvPolynomial (Fin n) k)) :
    pt x ∈ PrimeSpectrum.zeroLocus S ↔ ∀ p ∈ S, eval x p = 0 := by
  rw [PrimeSpectrum.mem_zeroLocus]
  exact Iff.rfl

private lemma eval_aeval {k : Type} [Field k] {n : ℕ}
    (F : Fin n → MvPolynomial (Fin n) k) (x : Fin n → k) (p : MvPolynomial (Fin n) k) :
    eval x (aeval F p) = eval (polyMapK F x) p := by
  have : (eval x).comp (aeval F : MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin n) k).toRingHom
      = eval (polyMapK F x) := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp
    · intro i; simp [polyMapK]
  exact RingHom.congr_fun this p

private lemma comap_pt {k : Type} [Field k] {n : ℕ}
    (F : Fin n → MvPolynomial (Fin n) k) (x : Fin n → k) :
    PrimeSpectrum.comap (aeval F : MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin n) k).toRingHom
      (pt x) = pt (polyMapK F x) := by
  ext p
  change eval x (aeval F p) = 0 ↔ eval (polyMapK F x) p = 0
  rw [eval_aeval]

private lemma pt_injective {k : Type} [Field k] {n : ℕ} {x y : Fin n → k}
    (h : pt x = pt y) : x = y := by
  funext i
  have h1 : (X i - C (x i) : MvPolynomial (Fin n) k) ∈ (pt x).asIdeal := by
    change eval x (X i - C (x i)) = 0
    simp
  rw [h] at h1
  have h2 : eval y (X i - C (x i) : MvPolynomial (Fin n) k) = 0 := h1
  simp only [map_sub, eval_X, eval_C] at h2
  exact (sub_eq_zero.1 h2).symm

private lemma isClosed_pt {k : Type} [Field k] {n : ℕ} (x : Fin n → k) :
    IsClosed ({pt x} : Set (PrimeSpectrum (MvPolynomial (Fin n) k))) := by
  rw [PrimeSpectrum.isClosed_singleton_iff_isMaximal]
  exact RingHom.ker_isMaximal_of_surjective _ fun c => ⟨C c, eval_C c⟩

private lemma exists_pt_of_isClosed {k : Type} [Field k] [IsAlgClosed k] {n : ℕ}
    (q : PrimeSpectrum (MvPolynomial (Fin n) k))
    (hq : IsClosed ({q} : Set (PrimeSpectrum (MvPolynomial (Fin n) k)))) :
    ∃ x, q = pt x := by
  rw [PrimeSpectrum.isClosed_singleton_iff_isMaximal] at hq
  obtain ⟨x, hx⟩ := (isMaximal_iff_eq_vanishingIdeal_singleton).1 hq
  refine ⟨x, PrimeSpectrum.ext ?_⟩
  rw [hx]
  ext p
  change p ∈ vanishingIdeal k {x} ↔ eval x p = 0
  simp [mem_vanishingIdeal_iff]

private theorem part2 :
    ∀ (k : Type) [Field k] [IsAlgClosed k] (n : ℕ), 0 < n →
      ∀ F : Fin n → MvPolynomial (Fin n) k,
        (∀ x : Fin n → k, MvPolynomial.eval x (jacobianK F).det ≠ 0) →
        ∀ U : Set (Fin n → k), IsZariskiOpenK U → IsZariskiOpenK (polyMapK F '' U) := by
  intro k _ _ n _ F hJ U hU
  obtain ⟨S, hS⟩ := hU
  have hu : IsUnit (Matrix.of fun i j : Fin n => pderiv ((Equiv.refl (Fin n)) j) (F i)).det :=
    isUnit_of_eval_ne_zero _ hJ
  have hopen := isOpenMap_comap (Equiv.refl (Fin n)) F hu
  have hUmem : ∀ x, x ∈ U ↔ pt x ∈ (PrimeSpectrum.zeroLocus S)ᶜ := by
    intro x
    rw [Set.mem_compl_iff, pt_mem_zeroLocus, ← not_iff_not, not_not]
    have : x ∈ Uᶜ ↔ ∀ p ∈ S, eval x p = 0 := by rw [hS]; exact Iff.rfl
    rw [← this, Set.mem_compl_iff]
  have hUo : IsOpen ((PrimeSpectrum.zeroLocus S)ᶜ : Set (PrimeSpectrum (MvPolynomial (Fin n) k))) :=
    (PrimeSpectrum.isClosed_zeroLocus S).isOpen_compl
  have hWo := hopen _ hUo
  obtain ⟨T, hT⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus _).1 hWo.isClosed_compl
  refine ⟨T, ?_⟩
  ext y
  change y ∉ _ ↔ ∀ p ∈ T, eval y p = 0
  rw [← pt_mem_zeroLocus, ← hT, Set.mem_compl_iff, not_iff_not]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨pt x, (hUmem x).1 hx, comap_pt F x⟩
  · rintro ⟨q, hq, hqy⟩
    have hne : (((PrimeSpectrum.zeroLocus S)ᶜ : Set (PrimeSpectrum (MvPolynomial (Fin n) k))) ∩
        PrimeSpectrum.comap (aeval F : MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin n) k).toRingHom
          ⁻¹' {pt y}).Nonempty := ⟨q, hq, hqy⟩
    have hlc := hUo.isLocallyClosed.inter
      ((isClosed_pt y).preimage (PrimeSpectrum.continuous_comap
        (aeval F : MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin n) k).toRingHom)).isLocallyClosed
    obtain ⟨q', ⟨hq'U, hq'y⟩, hq'c⟩ := nonempty_inter_closedPoints hne hlc
    obtain ⟨x, rfl⟩ := exists_pt_of_isClosed q' hq'c
    refine ⟨x, (hUmem x).2 hq'U, ?_⟩
    have h3 : PrimeSpectrum.comap _ (pt x) = pt y := hq'y
    rw [comap_pt] at h3
    exact pt_injective h3

private theorem part3 :
    ∀ (k : Type) [Field k] [IsAlgClosed k] (X Y : Scheme.{0})
      (pX : X ⟶ Spec (CommRingCat.of k)) (pY : Y ⟶ Spec (CommRingCat.of k))
      [Smooth pX] [Smooth pY] (f : X ⟶ Y),
      f ≫ pY = pX → (Smooth f ∨ Etale f) →
      UniversallyOpen f ∧ IsOpenMap f.base := by
  intro k _ _ X Y pX pY _ _ f _ hsm
  have : Smooth f := by
    rcases hsm with h | h
    · exact h
    · have : Etale f := h
      infer_instance
  have : UniversallyOpen f := inferInstance
  exact ⟨inferInstance, f.isOpenMap⟩

end OMA.P_mo_314055_c2

theorem OMA.solution : type_of% @OMA.S_mo_314055_c2.main :=
  ⟨fun n hn F hJ U hU => OMA.P_mo_314055_c2.part2 ℂ n hn F hJ U hU,
   OMA.P_mo_314055_c2.part2,
   OMA.P_mo_314055_c2.part3⟩
