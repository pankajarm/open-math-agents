-- corrects: opg-generalized-path-connectedness-in-proximity-spaces
import Mathlib

/-!
# Generalized path-connectedness in proximity spaces

Source: https://www.openproblemgarden.org/op/generalized_path_connectedness_in_proximity_spaces
Credit: @pankajarm

Porton (Open Problem Garden, February 2014; also math.StackExchange question 642337) lets `δ` be a
proximity (the page links the Wikipedia definition) and calls a set `A` connected regarding `δ` iff
`∀ X, Y ∈ 𝒫 A ∖ {∅}, X ∪ Y = A → X δ Y`. The conjecture says that for every endofuncoid `μ` and every
set `U` the following are equivalent:
1. `U` is connected regarding `μ`;
2. for all `a, b ∈ U` there is a totally ordered set `P ⊆ U` with `min P = a`, `max P = b`, such that
   for every partition `{X, Y}` of `P` into two sets with `x < y` for all `x ∈ X`, `y ∈ Y`, we have
   `X [μ]* Y`.

Connectedness is defined on the page only for a proximity, and for a proximity `δ` the relation
`[δ]*` on sets is `δ` itself. So the conjecture is stated here for proximities.

The theorem below gives the full answer. It has two parts.
* Part one: (1) implies (2) for every relation `δ` between sets at all (so for every proximity and
  for the relation `[μ]*` of every endofuncoid). The proof takes `P = U`.
* Part two: (2) does not imply (1). There is a proximity space with a set `U` that satisfies (2) but
  is not connected. The proximity is moreover separated (`{x} δ {y}` only for `x = y`); Porton does
  not ask for separation, so this is more than needed. Example: the plane with its metric proximity
  (`X δ Y` iff the distance between `X` and `Y` is `0`), and `U` the union of two parallel lines.
  So the conjecture is false.

Conventions.
* `IsProximity δ` lists the axioms of a proximity exactly as in the Wikipedia definition that the
  page links: symmetry, `X δ Y → X ≠ ∅`, `X ∩ Y ≠ ∅ → X δ Y`, `X δ (Y ∪ Z) ↔ X δ Y ∨ X δ Z`, and
  `(∀ E, X δ E ∨ Y δ (univ ∖ E)) → X δ Y`.
* A totally ordered set `P ⊆ U` is a subset with some linear order on it, not one inherited from
  anywhere. It is given as a relation `le` that is reflexive, antisymmetric, transitive and total on
  `P`. `min P = a` and `max P = b` mean `a, b ∈ P` and `a ≤ p ≤ b` for every `p ∈ P`. `x < y` means
  `x ≤ y` and `x ≠ y`. A partition into two sets has two nonempty parts with union `P` (they are
  disjoint because of `x < y`).

Earlier work: proofs of the former edition were filed (open-math-agents #11797, #14234, #91277). The one in
#91277 is a counterexample on Bool for the former edition's definitions (non-symmetric funcoids and the
condition "X μ Y or Y μ X"); it does not apply to proximities. No corrected edition or review issue for this
problem is known to us.

The former edition is not Porton's question. It replaced his connectedness by a different notion,
`X ∩ Y = ∅ → μ.rel X Y ∨ μ.rel Y X`, and quantified over arbitrary funcoids, not necessarily symmetric, so
that no proximity appears: `ConnectedRegarding μ U := ∀ X Y, ... → X ∩ Y = ∅ → μ.rel X Y ∨ μ.rel Y X`.
-/

namespace OMA.S_opg_generalized_path_connectedness_in_proximity_spaces_c2

/-- `δ` is a proximity on `A` (Efremovich axioms, as in the Wikipedia definition). -/
structure IsProximity {A : Type} (δ : Set A → Set A → Prop) : Prop where
  /-- `X δ Y → Y δ X`. -/
  symm : ∀ X Y, δ X Y → δ Y X
  /-- `X δ Y → X ≠ ∅`. -/
  nonempty : ∀ X Y, δ X Y → X.Nonempty
  /-- `X ∩ Y ≠ ∅ → X δ Y`. -/
  of_inter : ∀ X Y, (X ∩ Y).Nonempty → δ X Y
  /-- `X δ (Y ∪ Z) ↔ X δ Y ∨ X δ Z`. -/
  union : ∀ X Y Z, δ X (Y ∪ Z) ↔ δ X Y ∨ δ X Z
  /-- If `X δ E` or `Y δ (univ ∖ E)` for every `E`, then `X δ Y`. -/
  sep : ∀ X Y, (∀ E, δ X E ∨ δ Y Eᶜ) → δ X Y

/-- The proximity `δ` is separated: `{x} δ {y}` only if `x = y`. -/
def IsSeparated {A : Type} (δ : Set A → Set A → Prop) : Prop :=
  ∀ x y : A, δ {x} {y} → x = y

/-- Porton's definition: `U` is connected regarding `δ` iff `X δ Y` for all nonempty `X, Y` with
`X ∪ Y = U`. -/
def ConnectedRegarding {A : Type} (δ : Set A → Set A → Prop) (U : Set A) : Prop :=
  ∀ X Y : Set A, X.Nonempty → Y.Nonempty → X ∪ Y = U → δ X Y

/-- Condition (2) of the conjecture: for all `a, b ∈ U` there is `P ⊆ U` with a linear order `le`
on it, `min P = a`, `max P = b`, such that `X δ Y` for every partition of `P` into nonempty `X, Y`
with `x < y` for all `x ∈ X`, `y ∈ Y`. -/
def OrderedPathCondition {A : Type} (δ : Set A → Set A → Prop) (U : Set A) : Prop :=
  ∀ a ∈ U, ∀ b ∈ U, ∃ (P : Set A) (le : A → A → Prop),
    P ⊆ U ∧
    (∀ x ∈ P, le x x) ∧
    (∀ x ∈ P, ∀ y ∈ P, le x y → le y x → x = y) ∧
    (∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, le x y → le y z → le x z) ∧
    (∀ x ∈ P, ∀ y ∈ P, le x y ∨ le y x) ∧
    a ∈ P ∧ b ∈ P ∧ (∀ p ∈ P, le a p ∧ le p b) ∧
    ∀ X Y : Set A, X.Nonempty → Y.Nonempty → X ∪ Y = P →
      (∀ x ∈ X, ∀ y ∈ Y, le x y ∧ x ≠ y) → δ X Y

theorem main :
    (∀ (A : Type) (δ : Set A → Set A → Prop) (U : Set A),
      ConnectedRegarding δ U → OrderedPathCondition δ U) ∧
    ∃ (A : Type) (δ : Set A → Set A → Prop) (U : Set A),
      IsProximity δ ∧ IsSeparated δ ∧ OrderedPathCondition δ U ∧ ¬ ConnectedRegarding δ U := by
  sorry

end OMA.S_opg_generalized_path_connectedness_in_proximity_spaces_c2
