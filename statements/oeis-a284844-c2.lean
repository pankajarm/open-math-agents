-- corrects: oeis-a284844
import Mathlib

/-!
# OEIS A284844: permutations of [n+3] with no circular 3-successions

Source: https://oeis.org/A284844 (Enrique Navarrete, 2017), with https://oeis.org/A055790

Credit: @pankajarm

a(n) is the number of permutations p of {1, ..., n+3} with no circular 3-succession. By the
entry, a circular 3-succession is a pair of neighbours p(i), p(i+1) with p(i+1) = p(i) + 3, or the
pair formed by the last and the first value if p(1) = p(n+3) + 3; the equation is between
integers, not modulo n+3 (the entry's example for n = 1 and its data fix this). R. J. Mathar's
conjecture (15 July 2017) is a(n) = (n+3) A055790(n+1).

The merged statement oeis-a284844 left A055790 out: it compared a(n) with n+3 times the number of
the same permutations that start with the least value, which is only the rotation of a permutation.
Here a(n) is the count above and A055790 is defined on its own.

Definitions. Permutations act on `Fin (n + 3)`, positions and values running from 0 to n+2
instead of 1 to n+3, which does not change differences of values. A055790 is defined by the recurrence in its name, a(0) = 0, a(1) = 2,
a(n) = n a(n-1) + (n-2) a(n-2).

What is stated, for every n >= 0 (n = 0 counts all permutations of {1, ..., 3}): Mathar's
conjecture, and the entry's formula a(n) = (n+3) Sum_{j=0..n} (-1)^j binomial(n,j) (n-j+2)!.

Earlier work. Enrique Navarrete, Forbidden Substrings In Circular K-Successions, arXiv:1702.02637
(2017), Proposition 2.1, proves in prose the count of permutations with no circular k-succession,
through the number of linear arrangements with no k-succession of one element less, and the
entry's formula is his (see also his arXiv:1610.06217). Mathar's conjecture follows from it with
Euler's classical difference table. What is claimed here is the Lean formalisation only. CydeWeys's
upstream review issue 190681 pointed out that the merged statement (upstream pull request 43384)
omits A055790.
-/

namespace OMA.S_oeis_a284844_c2

/-- No circular 3-succession: whenever position `j` follows position `i`, the first position
following the last one, the value at `j` is not 3 more than the value at `i`. -/
def NoCircSucc {m : ℕ} (p : Equiv.Perm (Fin m)) : Prop :=
  ∀ i j : Fin m, (j.val = i.val + 1 ∨ (i.val + 1 = m ∧ j.val = 0)) → (p j).val ≠ (p i).val + 3

/-- A284844: the number of permutations of `n + 3` points with no circular 3-succession. -/
noncomputable def a (n : ℕ) : ℕ := Nat.card {p : Equiv.Perm (Fin (n + 3)) // NoCircSucc p}

/-- A055790: `a(n) = n a(n-1) + (n-2) a(n-2)`, `a(0) = 0`, `a(1) = 2`. -/
def A055790 : ℕ → ℕ
  | 0 => 0
  | 1 => 2
  | n + 2 => (n + 2) * A055790 (n + 1) + n * A055790 n

theorem main :
    (∀ n : ℕ, a n = (n + 3) * A055790 (n + 1)) ∧
    (∀ n : ℕ, (a n : ℤ) = ((n : ℤ) + 3) *
      ∑ j ∈ Finset.range (n + 1), (-1 : ℤ) ^ j * (n.choose j : ℤ) * ((n - j + 2).factorial : ℤ)) := by
  sorry

end OMA.S_oeis_a284844_c2
