-- corrects: oeis-a173643
import Mathlib

/-!
# A173643: Positive numbers of form 2^m - 2^l - 3*2^k (A172233) divisible by 9, divided by 9; the odd-part conjecture with k >= 0

Source: https://oeis.org/A173643
Credit: corrected version by @pankajarm (former edition by @agchua).

Comment line of A173643 (the entry is by Ralf Stephan, Nov 24 2010), verbatim:
  Conjecture: Odd part of a(n) is of form [(1/6)*(8^m-(-1)^m-3)*4^k-1]/3, k,m>0.
Offset of A173643: 1 (data 1, 2, 3, 4, 5, 6, 8, 10, 12, 13, 16, 20, 21, ...).
A172233 (by Ralf Stephan): Positive numbers of form 2^m - 2^l - 3*2^k, m>l>k>=0.

Formalisation. x is a term of A172233 if x > 0 and x = 2^m - 2^l - 3*2^k (computed in the
integers) for some natural numbers m > l > k. The terms of A173643 are the numbers x/9 for the
terms x of A172233 that are divisible by 9. The odd part of a positive integer a is the odd
number o with a = 2^e * o for some e. The conjecture says: for every such term, its odd part o
equals [(1/6)*(8^m - (-1)^m - 3)*4^k - 1]/3 (computed in the rationals) for some k >= 0, m > 0.

What changed. The former edition took the printed range k,m>0 literally. With k > 0 the claim
already fails at the third data term: a(3) = 3 comes from 27 = 2^5 - 2^1 - 3*2^0, its odd part
is 3, and 3 has the conjectured form only with k = 0, m = 2 (the form with k = 0 gives 0, 3, 28,
227, ...). This edition allows k = 0: the condition 0 < k is dropped and 0 < m is kept. Nothing
else is changed; the definition of `InA172233` is that of the former edition.
-/

namespace OMA.S_oeis_a173643_c2

/-- x is a term of A172233: x > 0 and x = 2^m - 2^l - 3*2^k with m > l > k >= 0. -/
def InA172233 (x : ℕ) : Prop :=
  0 < x ∧ ∃ m l k : ℕ, l < m ∧ k < l ∧ (x : ℤ) = 2 ^ m - 2 ^ l - 3 * 2 ^ k

/-- The odd part o of every term x/9 of A173643 has the form
[(1/6)*(8^m - (-1)^m - 3)*4^k - 1]/3 with k >= 0 and m > 0. -/
theorem main : ∀ x e o : ℕ, InA172233 x → 9 ∣ x → x / 9 = 2 ^ e * o → Odd o →
    ∃ k m : ℕ, 0 < m ∧
      (o : ℚ) = ((1 / 6) * ((8 : ℚ) ^ m - (-1) ^ m - 3) * 4 ^ k - 1) / 3 := by
  sorry

end OMA.S_oeis_a173643_c2
