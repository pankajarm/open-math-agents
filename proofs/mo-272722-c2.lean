import OMAStatements.S_mo_272722_c2
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.FieldTheory.Minpoly.Finite
import Mathlib.Data.Nat.Prime.Infinite

open AlgebraicGeometry CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_272722_c2.main := by
  have degrees (n : ℕ) : ∃ x : AlgebraicClosure ℚ, n < (minpoly ℚ x).natDegree := by
    obtain ⟨p,hp,prime⟩ := Nat.exists_infinite_primes (n+2)
    let : NeZero p := ⟨prime.ne_zero⟩
    obtain ⟨x,hx⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure ℚ) p
    refine ⟨x,?_⟩
    rw [← Polynomial.cyclotomic_eq_minpoly_rat hx prime.pos,
      Polynomial.natDegree_cyclotomic,Nat.totient_prime prime]
    omega
  have noRing (A : Type) [CommRing A] [Nontrivial A] (i : ℚ →+* A)
      (hi : i.FiniteType) : IsEmpty (AlgebraicClosure ℚ →+* A) := by
    refine ⟨fun j => ?_⟩
    have h : (j.comp (algebraMap ℚ (AlgebraicClosure ℚ))).FiniteType := by
      rw [RingHom.ext_rat (j.comp (algebraMap ℚ (AlgebraicClosure ℚ))) i]
      exact hi
    have fin := RingHom.finite_of_algHom_finiteType_of_isJacobsonRing _ j h
    let : Module.Finite ℚ (AlgebraicClosure ℚ) := RingHom.finite_algebraMap.mp fin
    obtain ⟨x,hx⟩ := degrees (Module.finrank ℚ (AlgebraicClosure ℚ))
    exact (not_lt_of_ge (minpoly.natDegree_le (A := ℚ) x)) hx
  refine ⟨degrees,noRing,?_⟩
  intro X hx g f hf
  obtain ⟨x⟩ := hx
  obtain ⟨A,j,hj,⟨y,_⟩,_⟩ :=
    Scheme.exists_affine_mem_range_and_range_subset (X := X) (U := ⊤) (x := x) trivial
  have : Nontrivial A := PrimeSpectrum.nontrivial y
  have hjf : LocallyOfFiniteType (j ≫ f) := inferInstance
  obtain ⟨i,hi⟩ := Spec.homEquiv.symm.surjective (j ≫ f)
  obtain ⟨k,_⟩ := Spec.homEquiv.symm.surjective (j ≫ g)
  change Spec.map i = j ≫ f at hi
  rw [← hi] at hjf
  have h : i.hom.FiniteType := HasRingHomProperty.Spec_iff.mp hjf
  exact (noRing A i.hom h).false k.hom
