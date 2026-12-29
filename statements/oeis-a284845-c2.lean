-- corrects: oeis-a284845
import Mathlib

/-!
# OEIS A284845: permutations of [n+4] with no circular 4-successions

Source: https://oeis.org/A284845 (Enrique Navarrete, 2017), with https://oeis.org/A277609

Credit: @pankajarm

a(n) is the number of permutations p of {1, ..., n+4} with no circular 4-succession. By the
entry, a circular 4-succession is a pair of neighbours p(i), p(i+1) with p(i+1) = p(i) + 4, or the
pair formed by the last and the first value if p(1) = p(n+4) + 4; the equation is between
integers, not modulo n+4 (the entry's example for n = 1 and its data fix this). R. J. Mathar's
conjecture (15 July 2017) is a(n) = (n+4) A277609(n+3).

The merged statement oeis-a284845 left A277609 out: it compared a(n) with n+4 times the number of
the same permutations that start with the least value, which is only the rotation of a permutation.
Here a(n) is the count above and A277609 is defined on its own.

Definitions. Permutations act on `Fin (n + 4)`, positions and values running from 0 to n+3
instead of 1 to n+4, which does not change differences of values. A277609 is by its name the fourth column of Euler's difference table A068106, the
triangle T(n,k), 0 <= k <= n, with T(n,n) = n! and T(n,k) = T(n,k+1) - T(n-1,k) for k < n; the
fourth column is k = 3, and A277609(n) = T(n,3) for n >= 3, preceded by zeros.

What is stated, for every n >= 0 (n = 0 counts all permutations of {1, ..., 4}): Mathar's
conjecture, and the entry's formula a(n) = (n+4) Sum_{j=0..n} (-1)^j binomial(n,j) (n-j+3)!.

Earlier work. Enrique Navarrete, Forbidden Substrings In Circular K-Successions, arXiv:1702.02637
(2017), Proposition 2.1, proves in prose the count of permutations with no circular k-succession,
through the number of linear arrangements with no k-succession of one element less, and the
entry's formula is his (see also his arXiv:1610.06217). Mathar's conjecture follows from it with
Euler's classical difference table. What is claimed here is the Lean formalisation only. CydeWeys's
upstream review issue 190682 pointed out that the merged statement (upstream pull request 43624)
omits A277609.
-/

namespace OMA.S_oeis_a284845_c2

/-- No circular 4-succession: whenever position `j` follows position `i`, the first position
following the last one, the value at `j` is not 4 more than the value at `i`. -/
def NoCircSucc {m : ℕ} (p : Equiv.Perm (Fin m)) : Prop :=
  ∀ i j : Fin m, (j.val = i.val + 1 ∨ (i.val + 1 = m ∧ j.val = 0)) → (p j).val ≠ (p i).val + 4

/-- A284845: the number of permutations of `n + 4` points with no circular 4-succession. -/
noncomputable def a (n : ℕ) : ℕ := Nat.card {p : Equiv.Perm (Fin (n + 4)) // NoCircSucc p}

/-- Euler's difference table A068106: `T(n,n) = n!` and `T(n,k) = T(n,k+1) - T(n-1,k)` for
`k < n`. Here `euler d k` is the entry `T(k + d, k)`, `d` places below the diagonal. -/
def euler : ℕ → ℕ → ℤ
  | 0, k => (k.factorial : ℤ)
  | d + 1, k => euler d (k + 1) - euler d k

/-- A277609: the fourth column `T(n,3)` of Euler's difference table, zero for `n < 3`. -/
def A277609 (n : ℕ) : ℤ := if n < 3 then 0 else euler (n - 3) 3

theorem main :
    (∀ n : ℕ, (a n : ℤ) = ((n : ℤ) + 4) * A277609 (n + 3)) ∧
    (∀ n : ℕ, (a n : ℤ) = ((n : ℤ) + 4) *
      ∑ j ∈ Finset.range (n + 1), (-1 : ℤ) ^ j * (n.choose j : ℤ) * ((n - j + 3).factorial : ℤ)) := by
  sorry

end OMA.S_oeis_a284845_c2
