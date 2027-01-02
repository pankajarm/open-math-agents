import OMAStatements.S_mo_246953_c2
import Mathlib

/-!
Automorphisms over `K` fix the perfect closure. A finitely generated perfect field has no differentials over `𝔽_p`, so it is finite.
-/

namespace Anab
open OMA.S_mo_246953_c2 IntermediateField

lemma cont {K A L B : Type} [Field K] [Field A] [Field L] [Field B] [Algebra K A] [Algebra L B] [Algebra.IsAlgebraic K A]
    (f : Gal(A/K) →* Gal(B/L)) (h : ∀ b : B, ∃ a : A, ∀ σ : Gal(A/K), σ a = a → f σ b = b) : Continuous f := by
  refine continuous_of_continuousAt_one f ?_
  rw [ContinuousAt, map_one]
  intro U hU
  obtain ⟨E, hE, hEU⟩ := (krullTopology_mem_nhds_one_iff L B U).mp hU
  choose a ha using h
  let b := Module.finBasis L E
  let F : IntermediateField K A := adjoin K (Set.range fun i => a (b i : B))
  have hF : FiniteDimensional K F := finiteDimensional_adjoin fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  refine Filter.mem_map.mpr ((krullTopology_mem_nhds_one_iff K A _).mpr ⟨F, hF, fun σ hσ => hEU ?_⟩)
  have h1 : ∀ i, f σ (b i : B) = b i := fun i => ha _ σ (by
    have := (mem_fixingSubgroup_iff F σ).mp hσ (a (b i)) (subset_adjoin _ _ ⟨i, rfl⟩)
    exact this)
  refine (mem_fixingSubgroup_iff E (f σ)).mpr fun x hx => ?_
  have h2 : ((f σ).toLinearMap ∘ₗ E.val.toLinearMap) = E.val.toLinearMap := b.ext fun i => h1 i
  exact LinearMap.congr_fun h2 ⟨x, hx⟩

/-- If every automorphism over `K` fixes the algebraic extension `L`, then `K` and `L` have the same absolute Galois group. -/
lemma same' {K A L : Type} [Field K] [Field A] [Field L] [Algebra K A] [Algebra K L] [Algebra L A] [IsScalarTower K L A]
    [Algebra.IsAlgebraic K A] [IsAlgClosed A] (h : ∀ (σ : Gal(A/K)) (x : L), σ (algebraMap L A x) = algebraMap L A x) :
    Nonempty (Gal(A/K) ≃ₜ* Gal(AlgebraicClosure L/L)) := by
  have : IsAlgClosure L A := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := K) _⟩
  let e : AlgebraicClosure L ≃ₐ[L] A := IsAlgClosure.equiv L _ _
  let ext (σ : Gal(A/K)) : A ≃ₐ[L] A := { σ.toRingEquiv with commutes' := h σ }
  let Φ : Gal(A/K) ≃* Gal(AlgebraicClosure L/L) :=
    { toFun := fun σ => (e.trans (ext σ)).trans e.symm
      invFun := fun τ => ((e.symm.trans τ).trans e).restrictScalars K
      left_inv := fun σ => by
        ext x
        change e (e.symm (σ (e (e.symm x)))) = σ x
        rw [e.apply_symm_apply, e.apply_symm_apply]
      right_inv := fun τ => by
        ext x
        change e.symm (e (τ (e.symm (e x)))) = τ x
        rw [e.symm_apply_apply, e.symm_apply_apply]
      map_mul' := fun σ τ => by
        ext x
        change e.symm (σ (τ (e x))) = e.symm (σ (e (e.symm (τ (e x)))))
        rw [e.apply_symm_apply] }
  have h1 : ∀ σ b, Φ σ b = e.symm (σ (e b)) := fun σ b => rfl
  have h2 : ∀ τ a, Φ.symm τ a = e (τ (e.symm a)) := fun τ a => rfl
  refine ⟨⟨Φ, cont Φ.toMonoidHom fun b => ⟨e b, fun σ hσ => ?_⟩, cont Φ.symm.toMonoidHom fun a => ⟨e.symm a, fun τ hτ => ?_⟩⟩⟩
  · change Φ σ b = b
    rw [h1, hσ, e.symm_apply_apply]
  · change Φ.symm τ a = a
    rw [h2, hτ, e.apply_symm_apply]

section
variable (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]

abbrev PC : Type := perfectClosure K (AlgebraicClosure K)

lemma perfect : PerfectField (PC K) := inferInstance

include p

lemma pow_mem (x : AlgebraicClosure K) (hx : x ∈ perfectClosure K (AlgebraicClosure K)) :
    ∃ n : ℕ, ∃ y : K, algebraMap K (AlgebraicClosure K) y = x ^ p ^ n := by
  have : ExpChar K p := ExpChar.prime Fact.out
  exact (mem_perfectClosure_iff_pow_mem p).mp hx

/-- Automorphisms over `K` are automorphisms over the perfect closure. -/
lemma fixes (σ : Gal(AlgebraicClosure K/K)) (x : PC K) : σ x = x := by
  have : ExpChar K p := ExpChar.prime Fact.out
  have : ExpChar (AlgebraicClosure K) p := expChar_of_injective_algebraMap (algebraMap K _).injective p
  obtain ⟨n, y, hy⟩ := pow_mem K p x x.2
  apply iterateFrobenius_inj (AlgebraicClosure K) p n
  rw [iterateFrobenius_def, iterateFrobenius_def, ← map_pow, ← hy, σ.commutes]

lemma same : SameGalois K (PC K) := same' (A := AlgebraicClosure K) (fixes K p)

lemma insep : ∃ i : K →+* PC K, ∀ x : PC K, ∃ n : ℕ, x ^ p ^ n ∈ i.range := by
  refine ⟨algebraMap K (PC K), fun x => ?_⟩
  obtain ⟨n, y, hy⟩ := pow_mem K p x x.2
  exact ⟨n, y, Subtype.ext hy⟩

lemma finite_of_perfect (h : IsFinGen K) [PerfectField K] : Finite K := by
  let : Algebra (ZMod p) K := ZMod.algebra K p
  have : ExpChar K p := ExpChar.prime Fact.out
  obtain ⟨S, hS⟩ := h
  have hfg : (⊤ : IntermediateField (ZMod p) K).FG := by
    refine ⟨S, ?_⟩
    rw [eq_top_iff]
    intro x _
    have : Subfield.closure (S : Set K) ≤ (adjoin (ZMod p) (S : Set K)).toSubfield :=
      Subfield.closure_le.mpr (subset_adjoin _ _)
    exact this (hS ▸ Subfield.mem_top x)
  have : Algebra.EssFiniteType (ZMod p) K := fg_top_iff.mp hfg
  have : Subsingleton (Ω[K⁄ZMod p]) := by
    have h1 : ∀ x : K, KaehlerDifferential.D (ZMod p) K x = 0 := fun x => by
      have : PerfectRing K p := PerfectField.toPerfectRing p
      obtain ⟨y, rfl⟩ := surjective_frobenius K p x
      rw [frobenius_def, Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul K, CharP.cast_eq_zero, zero_smul]
    refine (Submodule.subsingleton_iff K).mp (subsingleton_of_bot_eq_top ?_)
    rw [← KaehlerDifferential.span_range_derivation, eq_comm, Submodule.span_eq_bot]
    rintro _ ⟨x, rfl⟩
    exact h1 x
  have : Algebra.FormallyUnramified (ZMod p) K := ⟨inferInstance⟩
  have := Algebra.FormallyUnramified.finite_of_free (ZMod p) K
  exact Module.finite_of_finite (ZMod p)

end
end Anab

open OMA.S_mo_246953_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_246953_c2.main := by
  intro K _ p _ _
  have hiso : ¬ PerfectField K → IsEmpty (K ≃+* Anab.PC K) := fun h =>
    ⟨fun e => h (have := Anab.perfect K; PerfectField.of_ringEquiv e.symm)⟩
  refine ⟨fun h => ⟨Anab.PC K, inferInstance, Anab.same K p, hiso h, Anab.perfect K, Anab.insep K p⟩, fun hfg hinf => ?_⟩
  have h : ¬ PerfectField K := fun h => by
    have := Anab.finite_of_perfect K p hfg
    exact not_finite K
  refine ⟨h, Anab.PC K, inferInstance, Anab.same K p, hiso h, fun hL => ?_, Anab.insep K p⟩
  have := Anab.perfect K
  have : CharP (Anab.PC K) p := charP_of_injective_algebraMap (algebraMap K (Anab.PC K)).injective p
  have := Anab.finite_of_perfect (Anab.PC K) p hL
  have := Finite.of_injective _ (algebraMap K (Anab.PC K)).injective
  exact not_finite K
