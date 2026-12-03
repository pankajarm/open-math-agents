import OMAStatements.S_mo_210042
import Mathlib

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_210042.main := by
  intro k _ t locus
  have key : ∀ p : PrimeSpectrum k[X], p ∈ locus ↔ (X : k[X]) ∈ p.asIdeal := by
    intro p
    show Function.Surjective _ ↔ _
    rw [← Ideal.algebraMap_residueField_eq_zero]
    set c := algebraMap k[X] p.asIdeal.ResidueField t with hc
    show _ ↔ c = 0
    constructor
    · intro hs
      obtain ⟨f, hf⟩ := hs 1
      have hu : IsUnit (C c * X - 1) := IsUnit.of_mul_eq_one _ hf
      by_contra h0
      have hdeg := Polynomial.natDegree_eq_zero_of_isUnit hu
      have : (C c * X - 1).natDegree = 1 := by
        rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt] <;>
          simp [Polynomial.natDegree_C_mul_X _ h0]
      omega
    · intro h0 g
      refine ⟨-g, ?_⟩
      simp [h0]
  have hX : (X : k[X]) ≠ 0 := Polynomial.X_ne_zero
  let P0 : PrimeSpectrum k[X] := ⟨Ideal.span {X}, (Ideal.span_singleton_prime hX).2 Polynomial.prime_X⟩
  let B : PrimeSpectrum k[X] := ⟨⊥, Ideal.isPrime_bot⟩
  refine ⟨Set.ext key, ⟨P0, (key P0).2 (Ideal.subset_span rfl)⟩, ?_⟩
  intro hO
  have hs : B ⤳ P0 := (PrimeSpectrum.le_iff_specializes B P0).1 (by
    show (⊥ : Ideal k[X]) ≤ _
    exact bot_le)
  have hB := hs.mem_open hO ((key P0).2 (Ideal.subset_span rfl))
  have := (key B).1 hB
  exact hX ((Submodule.mem_bot _).1 this)
