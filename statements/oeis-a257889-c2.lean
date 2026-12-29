-- corrects: oeis-a257889
import Mathlib

/-!
# A257889: both of Hanna's divisibility conjectures, the second one settled by a counterexample (corrected edition)

Source: https://oeis.org/A257889
Credit: corrected version by @pankajarm (former edition by @caa1982).

A257889 (offset 0, Paul D. Hanna, Dec 13 2015): 'Terms satisfy: a(2*n) = a(n)*b(n) and
a(2*n+1) = a(n)*b(n+1) for n>=0 with a(0)=1, where A(x)^2 = Sum_{n>=0} b(n)*x^n and g.f.
A(x) = Sum_{n>=0} a(n)*x^n.' The terms begin 1, 1, 2, 5, 10, 28, 70, 170, 340, 960. The entry's
comments (verbatim):
'5 divides a(3*2^n) for n>=0 (conjecture).'
'5 does not divide a(3*2^n - 1) for n>=0 (conjecture).'

What changed. The former edition stated only the first comment, which follows from the
recurrence in two lines (a(3) = 5 and a(2m) = a(m) b(m)), and left out the second. This edition
keeps the first comment and settles the second one, with the same hypotheses on a and b as the
former edition, word for word. The second comment is false as printed: 5 does not divide
a(3*2^n - 1) for n = 0, ..., 9, but 5 divides a(3*2^10 - 1) = a(3071), a number of 1305 decimal
digits, because 5 divides b(1536) and a(3071) = a(1535) b(1536). Since
a(3*2^(n+1) - 1) = a(3*2^n - 1) b(3*2^n), the divisibility then holds for every n ≥ 10. So the
statement has three parts: the first comment for all n; the second comment for n < 10; and its
failure for every n ≥ 10. The value a(3071) lies beyond the entry's table of terms (n ≤ 2500);
it was computed for this edition with exact integers, and the computed terms agree with the
entry's table on all of n = 0, ..., 2500.

Conventions: as in the former edition, a and b are integer sequences with a(0) = a(1) = 1, b(n)
is the coefficient of x^n in the square of the power series with coefficients a, and the two
recurrences are assumed for n ≥ 1 (for n = 0 the second would read a(1) = 2 a(1)); these
hypotheses determine a and b. In the second and third parts 3 * 2 ^ n - 1 is a subtraction of
natural numbers with 3 * 2 ^ n ≥ 3, so nothing is cut off.

## Not covered

The entry's question about the limit of a(n)^(1/n).
-/

namespace OMA.S_oeis_a257889_c2

theorem main :
    ∀ (a b : ℕ → ℤ),
      a 0 = 1 →
      a 1 = 1 →
      (∀ n : ℕ, b n = PowerSeries.coeff n (PowerSeries.mk a ^ 2)) →
      (∀ n : ℕ, 1 ≤ n → a (2 * n) = a n * b n ∧ a (2 * n + 1) = a n * b (n + 1)) →
      (∀ n : ℕ, (5 : ℤ) ∣ a (3 * 2 ^ n)) ∧
      (∀ n : ℕ, n < 10 → ¬ (5 : ℤ) ∣ a (3 * 2 ^ n - 1)) ∧
      (∀ n : ℕ, 10 ≤ n → (5 : ℤ) ∣ a (3 * 2 ^ n - 1)) := by
  sorry

end OMA.S_oeis_a257889_c2
