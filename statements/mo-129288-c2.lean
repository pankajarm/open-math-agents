-- corrects: mo-129288
import Mathlib

/-!
# Valuation transfer between finite comparable families of asymptotics and Puiseux / Laurent series

Source: https://mathoverflow.net/questions/129288 (Nikita Kalinin, 2013-05-01).

The parent statement `mo-129288` (statement PR #165477 `@AndrewG179`, created 2026-12-01, merged
2026-12-04; proof PR #194377 `@Interne52105110`, created 2026-12-04, merged 2026-12-06; shorter
proof landed via site receipt 31118 `@faddat`, 2026-12-20, commit `c6b7959fd3`; batch PR #196747
`@xor2k` merged 2026-12-19 for another file while rejecting `proofs/mo-129288.lean` as superseded by
receipt 31118; closed proof PRs #205661 `@faddat`, #214156 `@Masquer`, #215681 `@kent234535`,
#215739 `@faddat`; open shorter-proof batch PR #343645 `@pankovpv`, 2026-12-23, modifying
`proofs/mo-129288.lean`; flagged in `content/community_review.json` and review issue #234125)
refuted a total order map on ALL positive real sequences using oscillating incomparable sequences,
omitting both the asker's finiteness/comparability hypothesis (MO comment #333454) and the positive
transfer principle and ordered-group valuation replacement asked for.

This corrected edition formalizes the complete transfer principle and exact obstructions for
MathOverflow 129288:
1. **Linear-Valuation Transfer Principle (Finite-Dimensional Comparable Sequence Spaces -> Real
   Polynomial / Puiseux Series)**:
   Let `V` be ANY finite-dimensional real vector space of sequences (`V : Submodule R (N -> R)`
   with `Module.Finite R V`) that is asymptotically comparable: every nonzero `x in V` is
   eventually nonzero (`∀ᶠ i, x i ≠ 0`) and every pair of nonzero elements `x, y in V` is
   asymptotically comparable (`x ≺ y`, `x ~ y`, or `y ≺ x`, where `x ~ y` iff `lim x_i/y_i = c ≠ 0`
   and `x ≺ y` iff `lim x_i/y_i = 0`). Then:
   - The asymptotic order gives a **discrete non-Archimedean valuation** `ord : V -> WithBot N`
     taking values in `{⊥, 0, 1, ..., d - 1}` (`d = finrank R V`, with exact ultrametric
     `ord (x + y) ≤ max (ord x) (ord y)`, equality when `ord x ≠ ord y`, and scalar invariance
     `ord (c • x) = ord x` for `c ≠ 0`).
   - **Exact Transfer to Polynomials / Puiseux Series**: There is an `R`-linear isomorphism
     `Phi : V ->_l[R] Polynomial R` onto `{p : Polynomial R // p = 0 ∨ p.natDegree < d}` (viewed
     as real Laurent/Puiseux polynomials with degree valuation, whose preimages of `X^0, ..., X^{d-1}`
     form a strictly ordered echelon asymptotic basis of `V`) that preserves:
     (a) ALL `R`-linear dependencies (`Phi` is an `R`-linear isomorphism onto `deg < d`),
     (b) ALL strict and weak asymptotic comparisons (`x ≺ y ↔ (Phi x).degree < (Phi y).degree` and
         `x ~ y ↔ (Phi x).degree = (Phi y).degree` for nonzero `x, y in V`), and
     (c) ALL exact limiting ratios (`Tendsto (fun i => x i / y i) atTop (nhds ((Phi x).leadingCoeff / (Phi y).leadingCoeff))`
         whenever `x ~ y`!).
     Consequently, EVERY argument about finitely many elements of `V` using only `R`-linear
     dependencies, relative valuations/orders, and leading-term ratios transfers verbatim to
     genuine polynomials / Puiseux series!
2. **Exact Necessity of Span Comparability (Cancellation Obstruction)**:
   Pairwise comparability of a finite generating set `{X_1, X_2, X_3}` does NOT suffice when
   leading terms can cancel: there exist three positive sequences `X_1, X_2, X_3` that are pairwise
   comparable (`X_3 ≺ X_1 ~ X_2`) whose difference `X_2 - X_1` is eventually nonzero yet
   asymptotically INCOMPARABLE with `X_3`.
3. **Multiplicative Valuation Replacement (Rosenlicht / Hardy-Field Ordered Abelian Value Group)**:
   On any **asymptotically comparable field of sequence germs** (`ComparableSeqField`: a subring
   `K.carrier <= (N -> R)` satisfying the germ dichotomy that every `x in K.carrier` is either
   eventually zero or eventually nonzero, with eventual multiplicative inverses in `K.carrier` and
   pairwise comparability for all eventually nonzero elements—covering every real Hardy field
   restricted to `N` such as `R(i, exp i)`), the quotient of eventually nonzero elements modulo `~`
   carries a canonical **totally ordered abelian group** `(G, +, ≤)` (the Rosenlicht value group)
   and a surjective **Krull valuation** `v` satisfying `v(x * y) = v(x) + v(y)`,
   `x ≺ y ↔ v(x) < v(y)`, `x ~ y ↔ v(x) = v(y)`, and the ultrametric inequality
   `v(x + y) ≤ max (v x) (v y)` whenever `x + y` is eventually nonzero.
4. **Rank-2 Obstruction to Real-Valued Multiplicative Order**:
   Explaining the asker's exact obstacle (why no single real-valued multiplicative order exists in
   general): the explicit positive sequences `f(i) = i + 1` and `g(i) = exp(i)` satisfy
   `f^k ≺ g` for EVERY `k : Z`, so NO multiplicative homomorphism `w : (N -> R) -> R` on the
   2-generator comparable subgroup `H = {f^m * g^n | m, n : Z}` can even preserve strict
   asymptotic order `≺` (and hence none can assign finite real orders capturing `≺` and `~` on `H`).

Earlier work:
- MathOverflow 129288 (asked 2013-05-01, 0 answers; 3 comments, 2013-05-02 to 2017-04-16):
  `S. Carnahan` (#333390, 2013-05-02) noted that `x |-> sin(pi/x)` vanishes at reciprocals of
  integers `1/i` without asymptotically vanishing near `0` (critiquing the `x_i = f(1/i)`
  identification); `Nikita Kalinin` (#333454, 2013-05-02) clarified that the question concerns a
  finite set of pairwise comparable asymptotics; `pfortuny` (#660989, 2017-04-16) pointed to Hardy
  fields, Rosenlicht's valuations, o-minimal structures, and van der Hoeven's transseries.
- Upstream parent `mo-129288` (`statements/mo-129288.lean` PR #165477 `@AndrewG179`, merged
  2026-12-04; `proofs/mo-129288.lean` PR #194377 `@Interne52105110`, merged 2026-12-06; shorter
  proof landed via site receipt 31118 `@faddat`, 2026-12-20, commit `c6b7959fd3`; batch PR #196747
  `@xor2k` merged 2026-12-19 for another file while rejecting `proofs/mo-129288.lean`; closed proof
  PRs #205661, #214156, #215681, #215739; open batch PR #343645 `@pankovpv`, 2026-12-23, modifying
  `proofs/mo-129288.lean`) refuted only a global total order on all positive real sequences.
- Review issue #234125 (`@CydeWeys`, 2026-12-09, confirmed by `@mradon1337` 2026-12-09 and
  `@Cameron-Lyons` 2026-12-17, closed 2026-12-29; recorded in `content/community_review.json`):
  `@ckpxgfnksd-max` (2026-12-09) posted a prose outline of the pairwise-cancellation counterexample,
  strictly ordered asymptotic basis for finite-dimensional comparable spaces via inductive linear
  functionals `v |-> lim(v/f)`, and non-Archimedean value group obstruction with `x^{-1}` and
  `e^{-x}` (no Lean formalization was posted).
-/

namespace OMA.S_mo_129288_c2

open Filter Topology

/-- Asymptotic equivalence `x ~ y`: `lim_{i -> infty} x i / y i = c` for some nonzero real `c`. -/
def AsympEquiv (x y : ℕ → ℝ) : Prop :=
  ∃ c : ℝ, c ≠ 0 ∧ Tendsto (fun i => x i / y i) atTop (𝓝 c)

/-- Strict asymptotic order `x ≺ y`: `lim_{i -> infty} x i / y i = 0`. -/
def AsympLt (x y : ℕ → ℝ) : Prop :=
  Tendsto (fun i => x i / y i) atTop (𝓝 0)

/-- Two sequences are asymptotically comparable iff `x ≺ y`, `x ~ y`, or `y ≺ x`. -/
def AsympComparable (x y : ℕ → ℝ) : Prop :=
  AsympLt x y ∨ AsympEquiv x y ∨ AsympLt y x

/-- A real subspace `V <= (N -> R)` is asymptotically comparable iff every nonzero element is
eventually nonzero and every pair of nonzero elements is asymptotically comparable. -/
def IsComparableSpace (V : Submodule ℝ (ℕ → ℝ)) : Prop :=
  (∀ x ∈ V, x ≠ 0 → ∀ᶠ i in atTop, x i ≠ 0) ∧
  (∀ x ∈ V, ∀ y ∈ V, x ≠ 0 → y ≠ 0 → AsympComparable x y)

/-- A multiplicative comparable family of sequence germs (Hardy-type field represented as a subring
`carrier <= (N -> R)` whose elements satisfy the germ dichotomy of being eventually zero or
eventually nonzero, with eventual inverses in `carrier` and pairwise asymptotic comparability for
all eventually nonzero elements). -/
structure ComparableSeqField where
  carrier : Subring (ℕ → ℝ)
  ev_zero_or_ne_zero : ∀ x ∈ carrier, (∀ᶠ i in atTop, x i = 0) ∨ (∀ᶠ i in atTop, x i ≠ 0)
  has_inv : ∀ x ∈ carrier, (∀ᶠ i in atTop, x i ≠ 0) →
    ∃ y ∈ carrier, ∀ᶠ i in atTop, x i * y i = 1
  comparable : ∀ x ∈ carrier, ∀ y ∈ carrier,
    (∀ᶠ i in atTop, x i ≠ 0) → (∀ᶠ i in atTop, y i ≠ 0) → AsympComparable x y

/-- Complete transfer principle and obstruction resolution of MathOverflow 129288. -/
theorem main :
    (∀ (V : Submodule ℝ (ℕ → ℝ)), Module.Finite ℝ V → IsComparableSpace V →
      let d := Module.finrank ℝ V
      ∃ (ord : V → WithBot ℕ) (Φ : V →ₗ[ℝ] Polynomial ℝ),
        (∀ x : V, ord x = ⊥ ↔ x = 0) ∧
        (∀ (x : V) (n : ℕ), ord x = n → n < d) ∧
        (∀ (c : ℝ) (x : V), c ≠ 0 → ord (c • x) = ord x) ∧
        (∀ x y : V, ord (x + y) ≤ max (ord x) (ord y)) ∧
        (∀ x y : V, ord x ≠ ord y → ord (x + y) = max (ord x) (ord y)) ∧
        (∀ x y : V, x ≠ 0 → y ≠ 0 → (AsympLt x.1 y.1 ↔ ord x < ord y)) ∧
        (∀ x y : V, x ≠ 0 → y ≠ 0 → (AsympEquiv x.1 y.1 ↔ ord x = ord y)) ∧
        Function.Injective Φ ∧
        (∀ p : Polynomial ℝ, (p = 0 ∨ p.natDegree < d) ↔ p ∈ LinearMap.range Φ) ∧
        (∀ x : V, (Φ x).degree = ord x) ∧
        (∀ x y : V, x ≠ 0 → y ≠ 0 → AsympEquiv x.1 y.1 →
          Tendsto (fun i => x.1 i / y.1 i) atTop
            (𝓝 ((Φ x).leadingCoeff / (Φ y).leadingCoeff)))) ∧
    (∃ X₁ X₂ X₃ : ℕ → ℝ,
      (∀ i, 0 < X₁ i ∧ 0 < X₂ i ∧ 0 < X₃ i) ∧
      AsympLt X₃ X₁ ∧ AsympLt X₃ X₂ ∧ AsympEquiv X₁ X₂ ∧
      (∀ᶠ i in atTop, (X₂ - X₁) i ≠ 0) ∧
      ¬ AsympComparable (X₂ - X₁) X₃) ∧
    (∀ K : ComparableSeqField,
      ∃ (G : Type) (_ : AddCommGroup G) (_ : LinearOrder G) (_ : IsOrderedAddMonoid G)
        (v : {x : ℕ → ℝ // x ∈ K.carrier ∧ ∀ᶠ i in atTop, x i ≠ 0} → G),
        Function.Surjective v ∧
        (∀ x y : {x : ℕ → ℝ // x ∈ K.carrier ∧ ∀ᶠ i in atTop, x i ≠ 0},
          AsympLt x.1 y.1 ↔ v x < v y) ∧
        (∀ x y : {x : ℕ → ℝ // x ∈ K.carrier ∧ ∀ᶠ i in atTop, x i ≠ 0},
          AsympEquiv x.1 y.1 ↔ v x = v y) ∧
        (∀ x y : {x : ℕ → ℝ // x ∈ K.carrier ∧ ∀ᶠ i in atTop, x i ≠ 0},
          ∃ xy : {z : ℕ → ℝ // z ∈ K.carrier ∧ ∀ᶠ i in atTop, z i ≠ 0},
            xy.1 = x.1 * y.1 ∧ v xy = v x + v y) ∧
        (∀ (x y s : {x : ℕ → ℝ // x ∈ K.carrier ∧ ∀ᶠ i in atTop, x i ≠ 0}),
          s.1 = x.1 + y.1 → v s ≤ max (v x) (v y))) ∧
    (let f : ℕ → ℝ := fun i => (i : ℝ) + 1
     let g : ℕ → ℝ := fun i => Real.exp (i : ℝ)
     let H : Set (ℕ → ℝ) := {h | ∃ m n : ℤ, h = fun i => (f i) ^ m * (g i) ^ n}
     (∀ k : ℤ, AsympLt (fun i => (f i) ^ k) g) ∧
     ¬ ∃ w : (ℕ → ℝ) → ℝ,
       (∀ a ∈ H, ∀ b ∈ H, w (a * b) = w a + w b) ∧
       (∀ a ∈ H, ∀ b ∈ H, AsympLt a b → w a < w b)) := by
  sorry

end OMA.S_mo_129288_c2
