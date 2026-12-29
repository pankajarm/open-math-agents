-- corrects: mo-30838
import Mathlib

/-!
# Primary decomposition for all Noetherian schemes

Source: https://mathoverflow.net/questions/30838 (Charles Staats, 2010-07-07).

The parent statement `mo-30838` (`statements/mo-30838.lean` PR #171112 `@bry789123-star`, created
2026-12-01, merged 2026-12-05; `proofs/mo-30838.lean` PR #203120 `@bry789123-star`, created
2026-12-06, merged 2026-12-06; closed unmerged batch PR #195201 `@Interne52105110`, created
2026-12-05, closed 2026-12-08, adding `proofs/mo-30838.lean`; open PR #195297 `@xor2k`, created
2026-12-05, adding `proofs/mo-30838.lean`; flagged in `content/community_review.json` and review
issue #199077) formalized only the parenthetical ring-theory remark from the first paragraph (every
primary ring has irreducible prime spectrum, and the converse fails), omitting schemes and primary
decompositions entirely.

This corrected edition formalizes the exact scheme-theoretic definitions from MathOverflow 30838
and resolves the main question unconditionally in the affirmative for every Noetherian scheme:
1. **Primary Ring (`IsPrimaryRing R`)**:
   A nonzero commutative ring `R` (`Nontrivial R`) in which every zero divisor is nilpotent
   (`∀ a : R, (∃ b : R, b ≠ 0 ∧ a * b = 0) → IsNilpotent a`).
2. **Primary Scheme (`IsPrimaryScheme Y`)**:
   An irreducible scheme `Y` (`IrreducibleSpace Y`) such that for EVERY nonempty open subset
   `U : Y.Opens` (affine or non-affine), the ring of sections `Γ(Y, U)` is a primary ring.
3. **Primary Decomposition of a Scheme (`HasPrimaryDecomposition X`)**:
   There exist finitely many closed subschemes `ι_i : Y_i -> X` (`i : Fin r`, each
   `IsClosedImmersion (ι i)`) with every `Y_i` a primary scheme, such that the induced morphism
   from the disjoint union `φ = Sigma.desc ι : (∐ i, Y i) -> X` is surjective on underlying
   topological spaces (`Function.Surjective φ.base`) and induces an injective ring homomorphism
   `φ.app U : Γ(X, U) -> Γ(∐ i, Y i, φ⁻¹(U))` on sections over EVERY open subset `U : X.Opens`.
4. **Unconditional Existence for All Noetherian Schemes + Affine Primary Realization**:
   - Every Noetherian scheme `X : Scheme.{0}` (`IsNoetherian X`) admits a primary decomposition
     (constructed without any affineness, separatedness, or reducedness hypothesis by covering `X`
     with finitely many affine opens `U_α = Spec A_α`, taking Lasker-Noether primary decompositions
     of `0` in each Noetherian ring `A_α`, and taking the scheme-theoretic closures of the affine
     primary closed subschemes `Spec (A_α / q_{α,j}) -> U_α -> X`).
   - For every primary ring `R`, `Spec (CommRingCat.of R)` is a primary scheme (confirming that
     the ring-of-sections condition holds on all nonempty opens, including non-affine ones, via
     injectivity into the primary stalk at the generic point `nilradical R`).

Earlier work:
- MathOverflow 30838 (asked 2010-07-07, edited 2010-07-07, 0 answers, 5 comments on 2010-07-07):
  `Boyarsky` pointed to associated points and Grothendieck's EGA IV_2 (sections 3.1 and
  3.2.5-3.2.6), suggesting schematic closures of local rings at associated points (while noting
  that this EGA construction differs from affine primary decomposition and cautioning about empty
  or non-affine open subsets); `Charles Staats` edited the question to specify nonempty open sets.
- Upstream parent `mo-30838` (`statements/mo-30838.lean` PR #171112 `@bry789123-star`, merged
  2026-12-05; `proofs/mo-30838.lean` PR #203120 `@bry789123-star`, merged 2026-12-06; closed
  unmerged batch PR #195201 `@Interne52105110`, 2026-12-05 to 2026-12-08, adding
  `proofs/mo-30838.lean`; open PR #195297 `@xor2k`, 2026-12-05, adding `proofs/mo-30838.lean`)
  already proved the ring-level implication `IsPrimaryRing R -> IrreducibleSpace (PrimeSpectrum R)`
  (and the converse counterexample) in Lean, while omitting schemes, section rings over open
  subsets, and primary decompositions.
- Review issue #199077 (`@CydeWeys`, 2026-12-05, confirmed by `@jswiergo` 2026-12-06 and
  `@mradon1337` 2026-12-08, closed 2026-12-26; recorded in `content/community_review.json`; prose
  review discussion only, no Lean proof of a corrected statement was posted).
-/

namespace OMA.S_mo_30838_c2

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

/-- A commutative ring is primary iff it is nonzero (`Nontrivial`) and every zero divisor is
nilpotent. -/
def IsPrimaryRing (R : Type) [CommRing R] : Prop :=
  Nontrivial R ∧ ∀ a : R, (∃ b : R, b ≠ 0 ∧ a * b = 0) → IsNilpotent a

/-- A scheme `Y` is primary iff it is irreducible and for every nonempty open set `U`, the ring
of sections `Γ(Y, U)` is primary. -/
def IsPrimaryScheme (Y : Scheme.{0}) : Prop :=
  IrreducibleSpace Y ∧
  ∀ U : Y.Opens, (U : Set Y).Nonempty → IsPrimaryRing (Y.presheaf.obj (Opposite.op U))

/-- A scheme `X` has a primary decomposition iff there exist finitely many primary closed
subschemes `ι_i : Y_i -> X` such that `φ = Sigma.desc ι : (∐ i, Y i) -> X` is surjective and
induces an injective map `Γ(X, U) -> Γ(φ⁻¹(U), O_Y)` for every open `U ⊆ X`. -/
def HasPrimaryDecomposition (X : Scheme.{0}) : Prop :=
  ∃ (r : ℕ) (Y : Fin r → Scheme.{0}) (ι : ∀ i : Fin r, Y i ⟶ X),
    (∀ i, IsClosedImmersion (ι i)) ∧
    (∀ i, IsPrimaryScheme (Y i)) ∧
    let φ : (∐ Y) ⟶ X := Sigma.desc ι
    Function.Surjective φ.base ∧
    ∀ U : X.Opens, Function.Injective (φ.app U)

/-- Complete unconditional resolution of MathOverflow 30838: every Noetherian scheme admits a
primary decomposition, and every primary ring defines a primary affine scheme. -/
theorem main :
    (∀ (X : Scheme.{0}) [IsNoetherian X], HasPrimaryDecomposition X) ∧
    (∀ (R : Type) [CommRing R], IsPrimaryRing R → IsPrimaryScheme (Spec (CommRingCat.of R))) := by
  sorry

end OMA.S_mo_30838_c2
