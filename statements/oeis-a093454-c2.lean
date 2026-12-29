-- corrects: oeis-a093454
import Mathlib

/-!
# A093454: a(n) = floor((LCM of next n numbers)/n!); only finitely many of the quotients are integers

Source: https://oeis.org/A093454
Credit: corrected version by @pankajarm (former edition by @Dugongue).

Comments of the entry (Amarnath Murthy, Apr 03 2004, offset 1):
  Conjecture: There are finitely many numbers of the form {LCM of next n numbers}/n!
  which are not integers.
  In the first three thousand terms, I found only five which are integers: 1, 2, 3, 4, 6.
  - Robert G. Wilson v
The n-th quotient uses the n-th block of n consecutive positive integers,
n*(n-1)/2 + 1, ..., n*(n+1)/2 (the entry's example for the block 16, ..., 21 is
LCM(16,17,18,19,20,21)/6!).

What changed. The former edition stated the conjecture as worded: finitely many n for which
the quotient is not an integer. That is false, and the second comment shows what is meant:
among the first three thousand quotients only those for n = 1, 2, 3, 4, 6 are integers, so
the non-integers are the rule. This edition states the claim with the word `not` removed:
there are finitely many n for which the quotient is an integer, that is, for which n! divides
the least common multiple of the n-th block. The definitions are those of the former edition.

Earlier work. According to the site's review entry for the former edition, its disproof
already shows that the quotient is not an integer for every n >= 16, and the same was public
before that in thatnealpatel/proofs (file A093454Refutation.lean); the finiteness stated here
follows from either. The proof filed with
this edition was written independently of both and uses the threshold n >= 14.
-/

namespace OMA.S_oeis_a093454_c2

/-- The `n`-th block of consecutive positive integers (1-indexed):
`n*(n-1)/2 + 1, ..., n*(n+1)/2`. -/
def block (n : ℕ) : Finset ℕ :=
  Finset.Icc (n * (n - 1) / 2 + 1) (n * (n + 1) / 2)

/-- The least common multiple of the `n`-th block of `n` consecutive positive integers. -/
def blockLcm (n : ℕ) : ℕ :=
  (block n).lcm id

theorem main :
    {n : ℕ | 1 ≤ n ∧ Nat.factorial n ∣ blockLcm n}.Finite := by
  sorry

end OMA.S_oeis_a093454_c2
