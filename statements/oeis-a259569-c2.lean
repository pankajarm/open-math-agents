-- corrects: oeis-a259569
import Mathlib

/-!
# OEIS A259569: face numbers of the convex hull of the permutations of (0, 1, ..., 1, 2)

Source: https://oeis.org/A259569 (Vincent J. Matsko, 2015)

Credit: @pankajarm

T(n,k), n >= 1, is the number of k-dimensional faces of the polytope that is the convex hull of
all permutations of the list (0, 1, ..., 1, 2) with n - 1 ones, in the space of dimension n + 1.
Kevin J. Gomez's conjecture (25 July 2017) is
Sum_{k=0..n-1} T(n,k) x^(n-k-1) = x^(n+1) - 2 (x+1)^(n+1) + (x+2)^(n+1).

The merged statement oeis-a259569 did not use the polytope: its T was defined by the recurrence
that the entry lists, which leaves an identity between binomial coefficients. Here T counts the
faces of the polytope itself.

Definitions. `Q n` is the convex hull in the real vector space of functions on `Fin (n + 1)`. A
nonempty face is the set of points of `Q n` at which some linear function attains its maximum
over `Q n`; the zero function gives `Q n` itself. For a polytope these are all its nonempty
faces. The dimension of a face is the dimension of its affine hull. The empty face, to which some
authors give dimension -1, is left out, as in the entry. `T n k` is the number of faces of
dimension k.

What is stated, for every n >= 1: the polytope has dimension n; it has finitely many faces (so
that no count is a default value of an infinite set), none of dimension above n; T(n,n) = 1, the
polytope itself; T(n,k) = binomial(n+1, k+2) (2^(k+2) - 2) for k < n, the closed form added to
the entry by Aadesh Tikhe in 2024; and Gomez's identity, as an identity of polynomials with
integer coefficients. The entry's first row, T(0,0) = 1, is set there by convention for n = 0,
where the list does not exist, and is not part of the claim.

Earlier work. Translated by the vector (1, ..., 1), the polytope is the root polytope of type A_n,
the convex hull of the vectors e_i - e_j with i different from j. Soojin Cho, Polytopes of roots
of type A_n, Bull. Austral. Math. Soc. 59 (1999), 391-402, Theorem 1 and Corollary 2, describes
its faces by pairs (I, J) of disjoint nonempty sets of indices, the face having dimension
|I| + |J| - 2, and counts them. So the closed form was proved on paper before the entry was
written, Gomez's identity follows from it by the binomial theorem, and the proof below follows
the same description of the faces. What is claimed here is the Lean formalisation only. The
merged statement (kristianstoyl, upstream pull request 52116) and its proof (SulkBash, 52569, and
a shorter one by adamwoodland-personal, 209873) treat the recurrence; stepsii's upstream review
issue 199372 (2026-12-05) pointed out that the polytope was missing.
-/

namespace OMA.S_oeis_a259569_c2

open Polynomial

/-- The list (0, 1, ..., 1, 2) with n - 1 ones, as a vector with n + 1 coordinates (n ≥ 1). -/
def base (n : ℕ) : Fin (n + 1) → ℝ :=
  fun i => if i = 0 then 0 else if i = Fin.last n then 2 else 1

/-- The polytope of the entry: the convex hull of all permutations of the list. -/
def Q (n : ℕ) : Set (Fin (n + 1) → ℝ) :=
  convexHull ℝ {v | ∃ σ : Equiv.Perm (Fin (n + 1)), v = base n ∘ σ}

/-- The nonempty faces of the polytope: the sets of points of `Q n` where some linear function
attains its maximum over `Q n` (the zero function gives `Q n` itself). -/
def IsFace (n : ℕ) (F : Set (Fin (n + 1) → ℝ)) : Prop :=
  F.Nonempty ∧ ∃ l : (Fin (n + 1) → ℝ) →ₗ[ℝ] ℝ, F = {x ∈ Q n | ∀ y ∈ Q n, l y ≤ l x}

/-- The dimension of a set: the dimension of its affine hull. -/
noncomputable def dim {n : ℕ} (F : Set (Fin (n + 1) → ℝ)) : ℕ :=
  Module.finrank ℝ (vectorSpan ℝ F)

/-- A259569: the number of k-dimensional faces of the polytope. -/
noncomputable def T (n k : ℕ) : ℕ := Set.ncard {F | IsFace n F ∧ dim F = k}

theorem main : ∀ n : ℕ, 1 ≤ n →
    dim (Q n) = n ∧
    {F | IsFace n F}.Finite ∧
    (∀ F, IsFace n F → dim F ≤ n) ∧
    T n n = 1 ∧
    (∀ k, k < n → T n k = (n + 1).choose (k + 2) * (2 ^ (k + 2) - 2)) ∧
    ∑ k ∈ Finset.range n, C (T n k : ℤ) * X ^ (n - k - 1) =
      (X : ℤ[X]) ^ (n + 1) - 2 * (X + 1) ^ (n + 1) + (X + 2) ^ (n + 1) := by
  sorry

end OMA.S_oeis_a259569_c2
