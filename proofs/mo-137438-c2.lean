import OMAStatements.S_mo_137438_c2
import Mathlib.RingTheory.Invariant.Basic
import Mathlib.RingTheory.Adjoin.Tower
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Ideal.GoingUp

open scoped Pointwise
open PrimeSpectrum Polynomial

private lemma liftPoint {A R Ω : Type} [CommRing A] [CommRing R] [Algebra A R]
    [FaithfulSMul A R] [Algebra.IsIntegral A R] [Field Ω] [IsAlgClosed Ω]
    (f : A →+* Ω) : ∃ g : R →+* Ω, ∀ a, g (algebraMap A R a) = f a := by
  let P := RingHom.ker f
  have : P.IsPrime := RingHom.ker_isPrime f
  obtain ⟨Q, _, hQ, hQP⟩ := Ideal.exists_ideal_over_prime_of_isIntegral P (⊥ : Ideal R)
    (by rw [Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective A R)]
        exact bot_le)
  have : Q.LiesOver P := (Ideal.liesOver_iff Q P).mpr hQP.symm
  let : Algebra (A ⧸ P) Ω := (RingHom.kerLift f).toAlgebra
  have : Module.IsTorsionFree (A ⧸ P) Ω :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr (RingHom.kerLift_injective f)
  let F : (R ⧸ Q) →ₐ[A ⧸ P] Ω := IsAlgClosed.lift
  refine ⟨F.toRingHom.comp (Ideal.Quotient.mk Q), fun a => ?_⟩
  exact (F.commutes (Ideal.Quotient.mk P a)).trans (RingHom.kerLift_mk f a)

private lemma commonTranslate {k R G Ω : Type} [Field k] [Infinite k] [CommRing R]
    [Algebra k R] [Group G] [Finite G] [MulSemiringAction G R] [SMulCommClass G k R]
    [Field Ω] [Algebra k Ω] (x y : R →ₐ[k] Ω)
    (h : x.comp (FixedPoints.subalgebra k R G).val =
      y.comp (FixedPoints.subalgebra k R G).val) : ∃ g : G, ∀ r : R, x (g • r) = y r := by
  classical
  let : Fintype G := Fintype.ofFinite G
  have localEq (r : R) : ∃ g : G, x (g • r) = y r := by
    have he : (MulSemiringAction.charpoly G r).map x.toRingHom =
        (MulSemiringAction.charpoly G r).map y.toRingHom := by
      ext n
      rw [coeff_map, coeff_map]
      exact DFunLike.congr_fun h ⟨_, fun g => MulSemiringAction.smul_coeff_charpoly r n g⟩
    have hz : eval (y r) ((MulSemiringAction.charpoly G r).map x.toRingHom) = 0 := by
      rw [he, eval_map]
      exact (eval₂_at_apply y.toRingHom r).trans
        (by rw [MulSemiringAction.eval_charpoly, map_zero])
    rw [MulSemiringAction.charpoly_eq, Polynomial.map_prod, eval_prod] at hz
    obtain ⟨g, _, hgr⟩ := Finset.prod_eq_zero_iff.mp hz
    simp only [Polynomial.map_sub, map_X, map_C, eval_sub, eval_X, eval_C] at hgr
    exact ⟨g, (sub_eq_zero.mp hgr).symm⟩
  let E (g : G) := LinearMap.ker
    ((x.comp (MulSemiringAction.toAlgHom k R g)).toLinearMap - y.toLinearMap)
  have mem (g : G) (r : R) : r ∈ E g ↔ x (g • r) = y r := by
    change x (g • r) - y r = 0 ↔ _
    exact sub_eq_zero
  by_contra hno
  have proper (g : G) : E g ≠ ⊤ := by
    intro eg
    exact hno ⟨g, fun r => (mem g r).mp (eg.symm ▸ Submodule.mem_top)⟩
  obtain ⟨r, hr⟩ := Submodule.exists_forall_notMem_of_forall_ne_top E proper
  obtain ⟨g, hg⟩ := localEq r
  exact hr g ((mem g r).mpr hg)

set_option maxHeartbeats 1400000 in
theorem OMA.solution : type_of% @OMA.S_mo_137438_c2.main := by
  intro k R G _ _ _ _ _ _ _ _ _
  let A := FixedPoints.subalgebra k R G
  have : Algebra.IsInvariant A R G := ⟨fun r hr => ⟨⟨r, hr⟩, rfl⟩⟩
  have : Algebra.IsIntegral A R := Algebra.IsInvariant.isIntegral A R G
  have : Algebra.FiniteType A R := Algebra.FiniteType.of_restrictScalars_finiteType k A R
  have hfin : Module.Finite A R := Algebra.IsIntegral.finite
  have ht : Algebra.FiniteType k A :=
    ⟨fg_of_fg_of_fg k A R Algebra.FiniteType.out Module.Finite.fg_top
      (FaithfulSMul.algebraMap_injective A R)⟩
  obtain ⟨n, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp ht
  have hcl := isClosedMap_comap_of_isIntegral (algebraMap A R)
    (algebraMap_isIntegral_iff.mpr inferInstance)
  refine ⟨hfin, ⟨n, f, hf, isClosedEmbedding_comap_of_surjective A f.toRingHom hf⟩,
    hcl, hcl.isQuotientMap (continuous_comap _) (Algebra.IsIntegral.comap_surjective A R),
    ?_, ?_, ?_⟩
  · intro x y
    constructor
    · intro h
      exact Algebra.IsInvariant.exists_smul_of_under_eq A R G x.asIdeal y.asIdeal
        (congrArg PrimeSpectrum.asIdeal h)
    · rintro ⟨g, hg⟩
      apply PrimeSpectrum.ext
      change x.asIdeal.under A = y.asIdeal.under A
      rw [hg, Ideal.under_smul]
  · intro S _ _ φ
    constructor
    · intro h
      refine ⟨φ.codRestrict A (fun s g => h g s), rfl, ?_⟩
      intro ψ hψ
      exact AlgHom.ext fun s => Subtype.ext (DFunLike.congr_fun hψ s)
    · rintro ⟨ψ, hψ, _⟩ g s
      rw [← hψ]
      exact (ψ s).property g
  · intro Ω _ _ _
    refine ⟨?_, ?_⟩
    · intro φ
      obtain ⟨g, hg⟩ := liftPoint (R := R) φ.toRingHom
      have hkg (c : k) : g (algebraMap k R c) = algebraMap k Ω c := by
        rw [IsScalarTower.algebraMap_apply k A R, hg]
        exact φ.commutes c
      exact ⟨⟨g, hkg⟩, AlgHom.ext hg⟩
    · intro x y
      constructor
      · exact commonTranslate (G := G) x y
      · rintro ⟨g, hg⟩
        apply AlgHom.ext
        intro a
        have ha : g • (a.val : R) = a.val := a.property g
        exact (congrArg x ha).symm.trans (hg a.val)
