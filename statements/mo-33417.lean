import Mathlib

/-!
# Kahler forms on Cohen Macaulay spaces

Source: https://mathoverflow.net/questions/33417
Credit: @pankajarm

What is stated:
We refute the first of the asker's two questions: it is NOT true that for every `n`-dimensional
Cohen-Macaulay affine complex variety `Spec A`, the module `⋀[A]^n Ω[A/ℂ]` of top-degree
Kahler differential forms is torsion-free over `A`.

Reading choices:
- Following the asker's title (Kahler forms on Cohen Macaulay spaces) and the Whitney umbrella
  counterexample `{(x, y, z) ∈ ℂ^3 : x^2 - z y^2 = 0}` given in the thread, we formalize the
  algebraic complex affine version: an `n`-dimensional irreducible affine complex variety is a
  finitely generated Noetherian integral domain `A` over `ℂ` with Krull dimension `n`.
- A Noetherian local ring `R` is Cohen-Macaulay if its maximal ideal contains a regular sequence
  (in Mathlib's `RingTheory.Sequence.IsRegular`) of length equal to `ringKrullDim R`, and a
  Noetherian ring `A` is Cohen-Macaulay if `Localization.AtPrime p` is Cohen-Macaulay for every
  prime ideal `p` of `A`.
- Top-degree Kahler differential forms are modeled by Mathlib's `n`-th exterior power
  `ExteriorAlgebra.exteriorPower A n (KaehlerDifferential ℂ A)`, and having no torsion is
  Mathlib's `Module.IsTorsionFree A _`.

Asks left out:
- The second bulleted question (the relative version `Ω^n_{X/S}` for a Cohen-Macaulay morphism
  `f : X → S`) is left out; the first bulleted question is settled in the negative.

How it is settled:
Disproved using the Whitney umbrella coordinate ring `A = ℂ[x, y, z] / (x^2 - z y^2)`, realized
as the rank-2 free module `R × R` over `R = ℂ[y, z]` with `x^2 = z y^2`. It is a 2-dimensional
finitely generated Cohen-Macaulay integral domain over `ℂ`, yet the 2-form
`ω = (2z) (dx ∧ dy) + y (dx ∧ dz) ∈ ⋀[A]^2 Ω[A/ℂ]` is nonzero (detected by pulling back along
the derivation at `x = y = 0` into `ℂ[z]`) and satisfies `y • ω = 0` for the nonzero element
`y ∈ A`.
-/

namespace OMA.S_mo_33417

/-- A Noetherian local ring `R` is Cohen-Macaulay if its maximal ideal contains a regular
sequence of length equal to its Krull dimension. -/
def IsCohenMacaulayLocalRing (R : Type*) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] : Prop :=
  ∃ rs : List R,
    (∀ r ∈ rs, r ∈ IsLocalRing.maximalIdeal R) ∧
    RingTheory.Sequence.IsRegular R rs ∧
    (rs.length : WithBot ℕ∞) = ringKrullDim R

/-- A Noetherian commutative ring `R` is Cohen-Macaulay if its localization at every prime ideal
is a Cohen-Macaulay local ring. -/
def IsCohenMacaulayRing (R : Type*) [CommRing R] [IsNoetherianRing R] : Prop :=
  ∀ (p : Ideal R) [p.IsPrime], IsCohenMacaulayLocalRing (Localization.AtPrime p)

theorem main :
    ¬ (∀ (n : ℕ) (A : Type) [CommRing A] [Algebra ℂ A] [Algebra.FiniteType ℂ A]
        [IsDomain A] [IsNoetherianRing A],
        ringKrullDim A = (n : WithBot ℕ∞) →
        IsCohenMacaulayRing A →
        Module.IsTorsionFree A (ExteriorAlgebra.exteriorPower A n (KaehlerDifferential ℂ A))) := by
  sorry

end OMA.S_mo_33417
