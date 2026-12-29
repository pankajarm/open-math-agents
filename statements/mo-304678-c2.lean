-- corrects: mo-304678
import Mathlib

/-!
# Good range implies fair range (and not conversely) for parabolic subalgebras of root systems

Source: https://mathoverflow.net/questions/304678 (Hebe, 2018-07-10).

The parent statement `mo-304678` (flagged in community_review.json and issue #200709) only tested
the `SU(n, 1)` special case of the implication `(B) -> (A)` (the source question accidentally
swapped the names of weakly good and weakly fair range relative to Vogan 1988, p. 194, and
Knapp-Vogan), omitting Vogan's general theorem `(A) -> (B)` across arbitrary root systems and
parabolic Levi decompositions.

This corrected edition formalizes the complete answer to both questions of MathOverflow 304678
for finite Euclidean root systems with a positive system and parabolic Levi decomposition
`q = l + u` (defined by a grading element `x` with `0 <= inner x alpha` on positive roots, so
`Delta(l) = {alpha in Delta | inner x alpha = 0}` and `Delta(u) = {alpha in Delta | 0 < inner x alpha}`):
- Condition (A) (standard weakly good range):
    `forall alpha in Delta(u), 0 <= inner (lambda + rho) alpha`
  (and strictly good: `0 < inner (lambda + rho) alpha`).
- Condition (B) (standard weakly fair range):
    `forall alpha in Delta(u), 0 <= inner (lambda + rho(u)) alpha`
  (and strictly fair: `0 < inner (lambda + rho(u)) alpha`).

`main` proves:
1. `(A) -> (B)` ALWAYS holds (both weakly good -> weakly fair and strictly good -> strictly fair)
   for every finite Euclidean parabolic root system (in particular for every complex semisimple
   Lie algebra parabolic subalgebra) and every weight `lambda` orthogonal to all roots of `l`
   (proved by averaging over the Levi Weyl group `W_l`, which permutes `Delta(u)`, fixes
   `lambda` and `rho(u)`, and annihilates `rho(l)`).
2. `rho(u)` is always orthogonal to `Delta(l)`, and whenever `inner rho(l) alpha != 0` for some
   `alpha in Delta(u)` (as occurs on the highest root in the source question), `inner rho(l) (-)`
   takes BOTH strictly positive and strictly negative values on `Delta(u)`, explaining why
   `(A) -> (B)` holds without `inner rho(l) alpha <= 0` and why `lambda = -rho(u)` ALWAYS
   satisfies weak (B) while violating weak (A).
3. `(B)` does not imply `(A)`, even for STRICT (B) on an irreducible, reduced, crystallographic
   parabolic root system (realized in `EuclideanSpace R (Fin 3)` by type `A_2`, i.e. `sl_3`):
   there exist such a system `R` and a weight `lambda` orthogonal to `Delta(l)` where
   `inner rho(l) alpha` takes both positive and negative signs on `Delta(u)` and `lambda` is
   strictly fair (`0 < inner (lambda + rho(u)) alpha` for all `alpha in Delta(u)`) yet fails even
   weak (A) (`inner (lambda + rho) alpha < 0` for some `alpha in Delta(u)`).

Earlier work:
- MathOverflow 304678 comments (2018-07-11/12): `Carlo Beenakker` (#759963) pointed to D. A. Vogan
  (1988, p. 194) for the standard definitions and proof that good implies fair; `Hebe` (#760101)
  acknowledged the more precise definition in Vogan's paper.
- Upstream parent `statements/mo-304678.lean` and merged parent disproof PR #177993
  (`proofs/mo-304678.lean` by `@AndrewG179`, 2026-12-07; flagged in issue #200709 by `@CydeWeys`,
  confirmed by `@mradon1337` on 2026-12-06 and `@Cameron-Lyons` on 2026-12-16) tested only
  `SU(n, 1)` for the swapped direction `(B) -> (A)`. Review issue #200709 and its comments
  contained prose review discussion only and no Lean proof of the general root-system theorem
  `(A) -> (B)`.
-/

namespace OMA.S_mo_304678_c2

/-- Orthogonal reflection across the hyperplane orthogonal to `alpha` in a real inner product space. -/
noncomputable def orthRefl {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (α v : V) : V :=
  v - ((2 * inner ℝ v α) / inner ℝ α α) • α

/-- A finite Euclidean root system equipped with a positive system (given by a regular vector `v0`)
and a parabolic Levi decomposition `q = l + u` (given by a grading vector `x` nonnegative on
positive roots). -/
structure ParabolicRootSystem (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] where
  roots : Finset V
  zero_not_mem : (0 : V) ∉ roots
  refl_mem : ∀ α ∈ roots, ∀ β ∈ roots, orthRefl α β ∈ roots
  v0 : V
  v0_regular : ∀ α ∈ roots, inner ℝ v0 α ≠ 0
  x : V
  x_nonneg_pos : ∀ α ∈ roots, 0 < inner ℝ v0 α → 0 ≤ inner ℝ x α

/-- Crystallographic axiom: `2 * inner beta alpha / inner alpha alpha` is an integer for all roots. -/
def IsCrystallographic {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (R : ParabolicRootSystem V) : Prop :=
  ∀ α ∈ R.roots, ∀ β ∈ R.roots, ∃ k : ℤ, (2 * inner ℝ β α) / inner ℝ α α = (k : ℝ)

/-- Reduced axiom: the only scalar multiples of a root in `R.roots` are `+- alpha`. -/
def IsReduced {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (R : ParabolicRootSystem V) : Prop :=
  ∀ α ∈ R.roots, ∀ c : ℝ, c • α ∈ R.roots → c = 1 ∨ c = -1

/-- Irreducibility: `R.roots` is nonempty and cannot be partitioned into two nonempty mutually
orthogonal subsets (corresponding to a simple Lie algebra). -/
def IsIrreducible {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (R : ParabolicRootSystem V) : Prop :=
  R.roots.Nonempty ∧
  ∀ A B : Finset V, A.Nonempty → B.Nonempty →
    A ⊆ R.roots → B ⊆ R.roots → (∀ α ∈ R.roots, α ∈ A ∨ α ∈ B) →
    (∀ α ∈ A, ∀ β ∈ B, inner ℝ α β = 0) → False

/-- Positive roots `Delta^+ = {alpha in Delta | 0 < inner v0 alpha}`. -/
noncomputable def posRoots {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (R : ParabolicRootSystem V) : Finset V :=
  open Classical in R.roots.filter (fun α => 0 < inner ℝ R.v0 α)

/-- Levi roots `Delta(l) = {alpha in Delta | inner x alpha = 0}`. -/
noncomputable def leviRoots {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (R : ParabolicRootSystem V) : Finset V :=
  open Classical in R.roots.filter (fun α => inner ℝ R.x α = 0)

/-- Positive Levi roots `Delta^+(l) = {alpha in Delta^+ | inner x alpha = 0}`. -/
noncomputable def posLeviRoots {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (R : ParabolicRootSystem V) : Finset V :=
  open Classical in (posRoots R).filter (fun α => inner ℝ R.x α = 0)

/-- Nilradical roots `Delta(u) = {alpha in Delta | 0 < inner x alpha}` (all positive). -/
noncomputable def nilRoots {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (R : ParabolicRootSystem V) : Finset V :=
  open Classical in R.roots.filter (fun α => 0 < inner ℝ R.x α)

/-- Half-sum of all positive roots `rho`. -/
noncomputable def rho {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (R : ParabolicRootSystem V) : V :=
  ((1 : ℝ) / 2) • ∑ α ∈ posRoots R, α

/-- Half-sum of positive Levi roots `rho(l)`. -/
noncomputable def rhoL {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (R : ParabolicRootSystem V) : V :=
  ((1 : ℝ) / 2) • ∑ α ∈ posLeviRoots R, α

/-- Half-sum of nilradical roots `rho(u)`. -/
noncomputable def rhoU {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (R : ParabolicRootSystem V) : V :=
  ((1 : ℝ) / 2) • ∑ α ∈ nilRoots R, α

/-- Condition (A) (standard weakly good range): `inner (lam + rho) alpha >= 0` on `Delta(u)`. -/
def WeaklyGood {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (R : ParabolicRootSystem V) (lam : V) : Prop :=
  ∀ α ∈ nilRoots R, 0 ≤ inner ℝ (lam + rho R) α

/-- Strict Condition (A) (standard good range): `inner (lam + rho) alpha > 0` on `Delta(u)`. -/
def StrictlyGood {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (R : ParabolicRootSystem V) (lam : V) : Prop :=
  ∀ α ∈ nilRoots R, 0 < inner ℝ (lam + rho R) α

/-- Condition (B) (standard weakly fair range): `inner (lam + rho(u)) alpha >= 0` on `Delta(u)`. -/
def WeaklyFair {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (R : ParabolicRootSystem V) (lam : V) : Prop :=
  ∀ α ∈ nilRoots R, 0 ≤ inner ℝ (lam + rhoU R) α

/-- Strict Condition (B) (standard fair range): `inner (lam + rho(u)) alpha > 0` on `Delta(u)`. -/
def StrictlyFair {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (R : ParabolicRootSystem V) (lam : V) : Prop :=
  ∀ α ∈ nilRoots R, 0 < inner ℝ (lam + rhoU R) α

/-- Weight orthogonality to all Levi roots `Delta(l)`. -/
def OrthToLevi {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (R : ParabolicRootSystem V) (lam : V) : Prop :=
  ∀ β ∈ leviRoots R, inner ℝ lam β = 0

/-- Complete resolution of MathOverflow 304678:
(1) `rho = rho(l) + rho(u)` and `rho(u)` is orthogonal to `Delta(l)`.
(2) Condition (A) implies Condition (B) (both weakly and strictly) for every finite Euclidean
    parabolic root system and every weight orthogonal to `Delta(l)`.
(3) Whenever `inner rho(l) alpha != 0` for some `alpha in Delta(u)`, `inner rho(l) (-)` takes both
    positive and negative signs on `Delta(u)`, and `lam = -rho(u)` is orthogonal to `Delta(l)` and
    satisfies weak (B) while failing weak (A).
(4) An irreducible, reduced, crystallographic parabolic root system in `EuclideanSpace R (Fin 3)`
    (realized by type `A_2` / `sl_3`) showing that even STRICT (B) does not imply WEAK (A), and
    that `inner rho(l) alpha` takes both signs on `Delta(u)`. -/
theorem main :
    (∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
      (R : ParabolicRootSystem V),
      rho R = rhoL R + rhoU R ∧
      OrthToLevi R (rhoU R) ∧
      (∀ lam : V, OrthToLevi R lam → WeaklyGood R lam → WeaklyFair R lam) ∧
      (∀ lam : V, OrthToLevi R lam → StrictlyGood R lam → StrictlyFair R lam) ∧
      ((∃ α ∈ nilRoots R, inner ℝ (rhoL R) α ≠ 0) →
        (∃ α ∈ nilRoots R, 0 < inner ℝ (rhoL R) α) ∧
        (∃ α ∈ nilRoots R, inner ℝ (rhoL R) α < 0) ∧
        OrthToLevi R (-rhoU R) ∧
        WeaklyFair R (-rhoU R) ∧
        ¬ WeaklyGood R (-rhoU R))) ∧
    (∃ (R : ParabolicRootSystem (EuclideanSpace ℝ (Fin 3))) (lam : EuclideanSpace ℝ (Fin 3)),
      IsCrystallographic R ∧
      IsReduced R ∧
      IsIrreducible R ∧
      (∃ α ∈ nilRoots R, 0 < inner ℝ (rhoL R) α) ∧
      (∃ α ∈ nilRoots R, inner ℝ (rhoL R) α < 0) ∧
      OrthToLevi R lam ∧
      StrictlyFair R lam ∧
      ¬ WeaklyGood R lam) := by
  sorry

end OMA.S_mo_304678_c2
