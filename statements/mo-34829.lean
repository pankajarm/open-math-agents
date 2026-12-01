import Mathlib

/-!
# A morphism from proper to affine is constant?

Source: https://mathoverflow.net/questions/34829
Credit: @pankajarm

What is stated:
We refute the claim asked in the question: it is NOT true that for every base scheme `S`,
finitely presented morphisms `f : X ⟶ S` and `h : Y ⟶ S` with `h` affine, `f` faithfully flat
and separated with connected reduced geometric fibers, and `f` proper over a topologically dense
open subscheme `U ⊆ S`, every `S`-morphism `g : X ⟶ Y` must be constant (i.e., factor through
a section `s : S ⟶ Y`).

Reading choices:
- In the original question text, the sentence Suppose that g is affine precedes the morphism
  `g : X ⟶ Y` and refers to the target morphism `h : Y ⟶ S` (matching the title A morphism from
  proper to affine is constant?).
- Finitely presented is expressed via Mathlib's `LocallyOfFinitePresentation` together with
  `QuasiCompact` and `IsSeparated` (which implies `QuasiSeparated`); for `h`, `IsAffineHom h`
  already provides quasi-compactness and separatedness.
- Faithfully flat is expressed as `Flat f` and `Surjective f`.
- Connected reduced geometric fibers is expressed via Mathlib's `GeometricallyConnected f` and
  `GeometricallyReduced f`.
- Proper over a topologically dense open subscheme `U` of `S` is expressed as `U : S.Opens`,
  `Dense (U : Set S)`, and `IsProper (f ∣_ U)`.
- A constant `S`-morphism `g : X ⟶ Y` means one factoring through a section `s : S ⟶ Y`
  satisfying `s ≫ h = 𝟙 S` and `f ≫ s = g`.

Asks left out:
- None; this refutes the exact yes/no question asked.

How the source settles it:
The existing answers on MathOverflow note that the standard rigidity argument assumes properness
over all of `S` rather than merely over a topologically dense open subscheme `U ⊆ S`. We settle
the question in the negative with an explicit non-degenerate counterexample: take
`R = ℚ[t] ⊕ ℚ ε` with `ε^2 = t ε = 0` (the affine line with an embedded point at `t = 0`),
`S = Spec R`, `U = D(t) ⊆ S`, `X = ℙ¹_S \ {(t = 0, ∞)}` (the union of `D₊(X₀)` and
`D₊(X₁) ∩ π⁻¹(U)` inside `ℙ¹_S`), and `Y = 𝔸¹_S`. Then `U` is topologically dense in `S`,
`f ∣_ U` is isomorphic to `ℙ¹_U ⟶ U` (hence proper), every geometric fiber is `ℙ¹` or `𝔸¹`
(connected and reduced), and `f` is finitely presented, faithfully flat, and separated; yet the
global function equal to `ε z` on `D₊(X₀)` and `0` on `D₊(X₁) ∩ π⁻¹(U)` defines an `S`-morphism
`g : X ⟶ 𝔸¹_S` that does not factor through any section `S ⟶ 𝔸¹_S`.
-/

namespace OMA.S_mo_34829

open CategoryTheory AlgebraicGeometry

theorem main :
    ¬ (∀ (S X Y : Scheme.{0}) (f : X ⟶ S) (h : Y ⟶ S)
        [LocallyOfFinitePresentation f] [QuasiCompact f] [Flat f] [Surjective f]
        [IsSeparated f] [GeometricallyConnected f] [GeometricallyReduced f]
        [LocallyOfFinitePresentation h] [IsAffineHom h]
        (U : S.Opens),
        Dense (U : Set S) →
        IsProper (f ∣_ U) →
        ∀ (g : X ⟶ Y), g ≫ h = f →
          ∃ s : S ⟶ Y, s ≫ h = 𝟙 S ∧ f ≫ s = g) := by
  sorry

end OMA.S_mo_34829
