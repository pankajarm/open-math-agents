-- corrects: oeis-a346214
import Mathlib

/-!
# A346214: the co-index of a random nilpotent binary matrix, with the range typo repaired

The live OEIS entry A346214 (read 2026-12-29, revision 31 of Jun 11 2025) says:
T(n,k) is the number of nilpotent n X n matrices over GF(2) with index k, 1 <= k <= n, n >= 1.
The index of a nilpotent matrix A is the smallest positive integer k such that A^k = 0.
Define the co-index of an n X n matrix A to be n - index(A). Let X_n be the random variable
that assigns to each nilpotent n X n matrix over GF(2) the value j in {0,1,...,n-1} of its
co-index. Conjecture: lim_{n->inf} P(X_n = j) = Product_{i>=1} 1-1/2^i * 2^((j-1)^2)/A002884(j).
Moreover, for j < 2n, T(n,n-j) = A002884(n)/(A002884(j)*2^(n - (j-1)^2)).
(Geoffrey Critzer, Jun 10 2025)

What changed against the first edition oeis-a346214. That edition copied the printed range
j < 2n, which allows every j < n, and it was refuted at n = 2, j = 1, where T(2,1) = 1 while
the formula would give 6/4. The printed range is a slip for 2j < n: the entry's own data
satisfy the formula at (n,j) = (3,1), (4,1), (5,2) and violate it at (3,2) and (4,2).
This edition keeps every definition of the first edition word for word and states

* the limiting distribution, for every fixed j, exactly as before (it was never touched by
  the refutation and is the claim the site asks about);
* the finite formula for all n and j with 2j < n, with denominators cleared as before;
* the failure of the printed range at n = 2, j = 1, so that the repair is visible in the
  statement itself.

Nothing is assumed: the count of all nilpotent matrices (Fine and Herstein, 2^(n^2-n))
is not taken as a hypothesis, it has to be proved from the definitions below. That the
finite formula fails for every j < n with 2j >= n is reported in the earlier work named
below; this edition states only the one failing case it needs.

Earlier work. The first edition was refuted by marcelopierry (upstream pull request 6086,
merged 2026-11-27) at n = 2, j = 1. The repaired range 2j < n, the finite formula on that
range and the limiting law were worked out informally, through Jordan types and centralizer
orders, by mariebks in upstream issue 184595 (2026-12-02), which cites Critzer's thesis,
Chen and Wang (arXiv 1709.04829, Theorem 3.2), Fine and Herstein, and Gerstenhaber. The
site's own review of the first edition also names n > 2j as the intended range. No Lean
proof of either part was found on upstream main, in upstream pull requests or issues.

Source: https://oeis.org/A346214
Credit: corrected version by @pankajarm (former edition by @DomTheDeveloper).
-/

namespace OMA.S_oeis_a346214_c2

open scoped BigOperators

abbrev BinaryMatrix (n : ℕ) := Matrix (Fin n) (Fin n) (ZMod 2)

/-- A002884 is the number of invertible binary n by n matrices. -/
def glOrder (n : ℕ) : ℕ :=
  ∏ i ∈ Finset.range n, (2 ^ n - 2 ^ i)

/-- Count matrices of exact positive nilpotency index k. -/
noncomputable def table (n k : ℕ) : ℕ :=
  Set.ncard {M : BinaryMatrix n | 0 < k ∧ M ^ k = 0 ∧
    ∀ i : ℕ, 0 < i → i < k → M ^ i ≠ 0}

noncomputable def nilpotents (n : ℕ) : ℕ :=
  Set.ncard {M : BinaryMatrix n | ∃ k : ℕ, 0 < k ∧ M ^ k = 0}

/-- The co-index is n minus the nilpotency index. -/
noncomputable def probability (n j : ℕ) : ℝ :=
  if j < n then (table n (n-j) : ℝ) / (nilpotents n : ℝ) else 0

/-- The limiting probability, the finite formula on the repaired range 2j < n, and the
failure of the printed range at n = 2, j = 1. The square of the distance from j to 1 is
the ordinary integer (j-1)^2, including j = 0. -/
theorem main :
    (∀ j : ℕ, Filter.Tendsto (fun n : ℕ => probability n j) Filter.atTop
      (nhds ((∏' i : ℕ, (1 - (1 : ℝ) / 2 ^ (i+1))) *
        (2 : ℝ) ^ ((Nat.dist j 1) ^ 2) / (glOrder j : ℝ)))) ∧
    (∀ n j : ℕ, 2 * j < n →
      table n (n-j) * glOrder j * 2 ^ n =
        glOrder n * 2 ^ ((Nat.dist j 1) ^ 2)) ∧
    ¬ (table 2 (2-1) * glOrder 1 * 2 ^ 2 = glOrder 2 * 2 ^ ((Nat.dist 1 1) ^ 2)) := by
  sorry

end OMA.S_oeis_a346214_c2
