import OMAStatements.S_mo_410290
import Mathlib

namespace OMA.W249

open scoped TensorProduct

universe u

lemma rev_aux {B A : Type u} [CommRing B] [CommRing A] [Algebra B A]
    (h : ∀ a : A, IsNilpotent (a ⊗ₜ[B] (1 : A) - (1 : A) ⊗ₜ[B] a))
    (P Q : Ideal A) [hP : P.IsPrime] [hQ : Q.IsPrime]
    (hc : P.comap (algebraMap B A) = Q.comap (algebraMap B A)) (a : A) (haP : a ∈ P)
    (haQ : a ∉ Q) : False := by
  let p := P.comap (algebraMap B A)
  let R := B ⧸ p
  let K := FractionRing (A ⧸ Q)
  let fP : R →+* A ⧸ P := Ideal.quotientMap P (algebraMap B A) le_rfl
  let fQ0 : R →+* A ⧸ Q := Ideal.quotientMap Q (algebraMap B A) (le_of_eq hc)
  let fQ : R →+* K := (algebraMap (A ⧸ Q) K).comp fQ0
  have iP : Function.Injective fP := Ideal.quotientMap_injective' le_rfl
  have iQ0 : Function.Injective fQ0 := Ideal.quotientMap_injective' (le_of_eq hc.symm)
  have iQ : Function.Injective fQ := (IsFractionRing.injective (A ⧸ Q) K).comp iQ0
  let _ : Algebra R (A ⧸ P) := fP.toAlgebra
  let _ : Algebra R K := fQ.toAlgebra
  have : Nontrivial ((A ⧸ P) ⊗[R] K) :=
    Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_isDomain R (A ⧸ P) K iP iQ
  let gB : B →+* (A ⧸ P) ⊗[R] K := (algebraMap R ((A ⧸ P) ⊗[R] K)).comp (Ideal.Quotient.mk p)
  let _ : Algebra B ((A ⧸ P) ⊗[R] K) := gB.toAlgebra
  let φ1 : A →+* (A ⧸ P) ⊗[R] K :=
    Algebra.TensorProduct.includeLeftRingHom.comp (Ideal.Quotient.mk P)
  let φ2 : A →+* (A ⧸ P) ⊗[R] K :=
    (Algebra.TensorProduct.includeRight (R := R) (A := A ⧸ P) (B := K)).toRingHom.comp
      ((algebraMap (A ⧸ Q) K).comp (Ideal.Quotient.mk Q))
  have c1 : ∀ b : B, φ1 (algebraMap B A b) = algebraMap B ((A ⧸ P) ⊗[R] K) b := by
    intro b
    show _ = algebraMap R ((A ⧸ P) ⊗[R] K) (Ideal.Quotient.mk p b)
    rw [Algebra.TensorProduct.algebraMap_apply]
    rfl
  have c2 : ∀ b : B, φ2 (algebraMap B A b) = algebraMap B ((A ⧸ P) ⊗[R] K) b := by
    intro b
    show _ = algebraMap R ((A ⧸ P) ⊗[R] K) (Ideal.Quotient.mk p b)
    rw [Algebra.TensorProduct.algebraMap_apply']
    rfl
  let F1 : A →ₐ[B] (A ⧸ P) ⊗[R] K := { toRingHom := φ1, commutes' := c1 }
  let F2 : A →ₐ[B] (A ⧸ P) ⊗[R] K := { toRingHom := φ2, commutes' := c2 }
  let Φ := Algebra.TensorProduct.lift F1 F2 (fun _ _ => Commute.all _ _)
  have hN := (h a).map Φ
  have e1 : Φ (a ⊗ₜ[B] (1 : A) - (1 : A) ⊗ₜ[B] a) = - φ2 a := by
    rw [map_sub, Algebra.TensorProduct.lift_tmul, Algebra.TensorProduct.lift_tmul, map_one, map_one]
    have : F1 a = 0 := by
      show Algebra.TensorProduct.includeLeftRingHom (Ideal.Quotient.mk P a) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr haP, map_zero]
    rw [this, one_mul, mul_one, zero_sub]
    rfl
  rw [e1, isNilpotent_neg_iff] at hN
  have hu : IsUnit (algebraMap (A ⧸ Q) K (Ideal.Quotient.mk Q a)) := by
    apply IsUnit.mk0
    intro h0
    apply haQ
    have := (IsFractionRing.injective (A ⧸ Q) K) (h0.trans (map_zero _).symm)
    exact Ideal.Quotient.eq_zero_iff_mem.mp this
  have hu2 : IsUnit (φ2 a) := hu.map (Algebra.TensorProduct.includeRight (R := R) (A := A ⧸ P) (B := K))
  exact hN.not_isUnit hu2

lemma rev {B A : Type u} [CommRing B] [CommRing A] [Algebra B A]
    (h : ∀ a : A, IsNilpotent (a ⊗ₜ[B] (1 : A) - (1 : A) ⊗ₜ[B] a)) :
    Function.Injective (PrimeSpectrum.comap (algebraMap B A)) := by
  intro P Q hPQ
  have hc : P.asIdeal.comap (algebraMap B A) = Q.asIdeal.comap (algebraMap B A) := by
    have := congrArg PrimeSpectrum.asIdeal hPQ
    simpa using this
  by_contra hne
  have hne' : P.asIdeal ≠ Q.asIdeal := fun e => hne (PrimeSpectrum.ext e)
  by_cases h1 : P.asIdeal ≤ Q.asIdeal
  · have h2 : ¬ Q.asIdeal ≤ P.asIdeal := fun h2 => hne' (le_antisymm h1 h2)
    obtain ⟨a, haQ, haP⟩ := Set.not_subset.mp h2
    exact rev_aux h Q.asIdeal P.asIdeal hc.symm a haQ haP
  · obtain ⟨a, haP, haQ⟩ := Set.not_subset.mp h1
    exact rev_aux h P.asIdeal Q.asIdeal hc a haP haQ

lemma fwd {B A : Type u} [CommRing B] [CommRing A] [Algebra ℂ B] [Algebra ℂ A]
    [Algebra B A] [IsScalarTower ℂ B A] [Algebra.FiniteType ℂ A]
    (hinj : Function.Injective (PrimeSpectrum.comap (algebraMap B A))) (a : A) :
    IsNilpotent (a ⊗ₜ[B] (1 : A) - (1 : A) ⊗ₜ[B] a) := by
  haveI : Algebra.FiniteType B A := Algebra.FiniteType.of_restrictScalars_finiteType ℂ B A
  haveI : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := ℂ)
  haveI : IsJacobsonRing (A ⊗[B] A) := isJacobsonRing_of_finiteType (A := A)
  have hx : ∀ m : Ideal (A ⊗[B] A), m.IsMaximal →
      (a ⊗ₜ[B] (1 : A) - (1 : A) ⊗ₜ[B] a) ∈ m := by
    intro m hm
    letI : Field (A ⊗[B] A ⧸ m) := Ideal.Quotient.field m
    let f : A →+* A ⊗[B] A ⧸ m :=
      (Ideal.Quotient.mk m).comp Algebra.TensorProduct.includeLeftRingHom
    let g : A →+* A ⊗[B] A ⧸ m :=
      (Ideal.Quotient.mk m).comp (Algebra.TensorProduct.includeRight (R := B) (A := A) (B := A)).toRingHom
    have hfgB : ∀ b : B, f (algebraMap B A b) = g (algebraMap B A b) := by
      intro b
      show Ideal.Quotient.mk m (algebraMap B A b ⊗ₜ[B] (1 : A)) =
        Ideal.Quotient.mk m ((1 : A) ⊗ₜ[B] algebraMap B A b)
      rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
    have hfgC : ∀ c : ℂ, f (algebraMap ℂ A c) = g (algebraMap ℂ A c) := by
      intro c
      rw [IsScalarTower.algebraMap_apply ℂ B A]
      exact hfgB _
    let ι : ℂ →+* A ⊗[B] A ⧸ m := f.comp (algebraMap ℂ A)
    have hι : ι.FiniteType := by
      apply RingHom.FiniteType.comp
      · apply RingHom.FiniteType.comp
        · exact RingHom.FiniteType.of_surjective _ Ideal.Quotient.mk_surjective
        · exact RingHom.finiteType_algebraMap.mpr (inferInstance : Algebra.FiniteType A (A ⊗[B] A))
      · exact RingHom.finiteType_algebraMap.mpr inferInstance
    have hfin : ι.Finite := RingHom.finite_iff_finiteType_of_isJacobsonRing.mpr hι
    have hbij := IsAlgClosed.ringHom_bijective_of_isIntegral ι hfin.to_isIntegral
    obtain ⟨c, hcc⟩ := hbij.2 (f a)
    have hker : RingHom.ker f = RingHom.ker g := by
      have := @hinj ⟨RingHom.ker f, RingHom.ker_isPrime f⟩ ⟨RingHom.ker g, RingHom.ker_isPrime g⟩ (by
        ext b
        simp only [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap, RingHom.mem_ker, hfgB])
      exact congrArg PrimeSpectrum.asIdeal this
    have h1 : a - algebraMap ℂ A c ∈ RingHom.ker f := by
      rw [RingHom.mem_ker, map_sub]
      show f a - ι c = 0
      rw [hcc, sub_self]
    rw [hker, RingHom.mem_ker, map_sub, sub_eq_zero, ← hfgC] at h1
    have h2 : f a = g a := by rw [h1]; exact hcc.symm
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub]
    exact sub_eq_zero.mpr h2
  have hj : (a ⊗ₜ[B] (1 : A) - (1 : A) ⊗ₜ[B] a) ∈ (⊥ : Ideal (A ⊗[B] A)).jacobson := by
    rw [Ideal.jacobson, Submodule.mem_sInf]
    rintro m ⟨-, hm⟩
    exact hx m hm
  have hle : (⊥ : Ideal (A ⊗[B] A)).jacobson ≤ (⊥ : Ideal (A ⊗[B] A)).radical := by
    rw [← IsJacobsonRing.out inferInstance (Ideal.radical_isRadical ⊥)]
    exact Ideal.jacobson_mono Ideal.le_radical
  obtain ⟨n, hn⟩ := (Ideal.mem_radical_iff).mp (hle hj)
  exact ⟨n, by simpa using hn⟩

theorem aux : ∀ (B A : Type u) [CommRing B] [CommRing A] [Algebra ℂ B] [Algebra ℂ A]
      [Algebra B A] [IsScalarTower ℂ B A]
      [Algebra.FiniteType ℂ B] [Algebra.FiniteType ℂ A] [IsReduced A] [IsReduced B],
      Function.Injective (PrimeSpectrum.comap (algebraMap B A)) ↔
        ∀ a : A, IsNilpotent (a ⊗ₜ[B] (1 : A) - (1 : A) ⊗ₜ[B] a) := by
  intro B A _ _ _ _ _ _ _ _ _ _
  exact ⟨fun h => fwd h, rev⟩

end OMA.W249

theorem OMA.solution : type_of% @OMA.S_mo_410290.main := OMA.W249.aux
