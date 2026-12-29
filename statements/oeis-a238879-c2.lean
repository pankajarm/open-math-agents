-- corrects: oeis-a238879
import Mathlib

/-!
# A238879: row sums of the generalized ballot triangle A238762, with the indices of the formula corrected

Source: https://oeis.org/A238879 (the triangle: https://oeis.org/A238762)
Credit: corrected version by @pankajarm (former edition by @agchua).

The entry (offset 0, terms 1, 1, 2, 5, 5, 21, 14, 84, 42, 330, 132, 1287, 429, 5005, ...) has
in its formula section:
  a(2n) = A000108(n), a(2n+1) = A002054(n) (conjectured). - _Ralf Stephan_, Mar 14 2014
A000108 (the Catalan numbers, Mathlib's catalan) has offset 0, and
A002054(m) = binomial(2m+1, m-1) has offset 1.

What changed. The former edition stated the formula with the printed indices, the second part
for n >= 1. Those indices are one too low against the entry's own terms: a(2) = 2 while
A000108(1) = 1, and a(3) = 5 while A002054(1) = 1. The form that fits the terms is
a(2n) = A000108(n+1), a(2n+1) = A002054(n+1): a(2) = 2 = A000108(2), a(4) = 5 = A000108(3),
a(3) = 5 = A002054(2), a(5) = 21 = A002054(3). This edition replaces n by n+1 on the right of
both parts and changes nothing else in the definitions. Since A002054(n+1) is within the range
of A002054 for every n >= 0, and a(1) = 1 = A002054(1), the second part no longer needs the
condition n >= 1.

Definition of A238762, from its formula section:
  T(0, 0) = 1; T(p, q) = 0 if p < 0 or p > q; T(p, q) = T(p-2, q) + (q mod 2) T(p-1, q-1) + T(p, q-2).
Row q of the triangle is T(0, q), ..., T(q, q), and a(q) is its sum. Below p and q are natural
numbers: a term T(p-2, q) with p < 2 or T(p-1, q-1) with p = 0 has a negative first argument, and a
term T(p, q-2) with q < 2 has p > q-2, so these terms are 0 by the rule above and are written as 0.
-/

namespace OMA.S_oeis_a238879_c2

/-- A238762: the generalized ballot numbers T(p, q), 0 ≤ p ≤ q (and 0 for p > q). -/
def T (p q : ℕ) : ℕ :=
  if p = 0 ∧ q = 0 then 1
  else if q < p then 0
  else (if _h : 2 ≤ p then T (p - 2) q else 0) +
    q % 2 * (if _h : 1 ≤ p then T (p - 1) (q - 1) else 0) +
    (if _h : 2 ≤ q then T p (q - 2) else 0)
termination_by p + q
decreasing_by all_goals omega

/-- A238879: the row sums of A238762. -/
def a (n : ℕ) : ℕ := ∑ p ∈ Finset.range (n + 1), T p n

/-- A002054: binomial(2m+1, m-1), offset 1. -/
def A002054 (m : ℕ) : ℕ := Nat.choose (2 * m + 1) (m - 1)

/-- The conjecture with the indices shifted: a(2n) = A000108(n+1) and a(2n+1) = A002054(n+1). -/
theorem main : (∀ n : ℕ, a (2 * n) = catalan (n + 1)) ∧
    (∀ n : ℕ, a (2 * n + 1) = A002054 (n + 1)) := by
  sorry

end OMA.S_oeis_a238879_c2
