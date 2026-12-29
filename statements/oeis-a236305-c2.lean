-- corrects: oeis-a236305
import Mathlib

/-!
# A236305: The number of P-positions in the game of Nim with up to 3 piles, allowing for piles of zero, such that the number of objects in each pile does not exceed n.

Source: https://oeis.org/A236305
Credit: corrected version by @pankajarm.

Formula line of A236305 by Thomas Baruchel, May 15 2018:
  a(n) = 4^floor(log(n)/log(2)) + 3*(n mod 2^floor(log(n)/log(2)))^2 (conjectured).
Offset 0. The P-positions of Nim are the tuples of pile sizes with Nim-sum (bitwise XOR) 0.
Piles of size 0 are allowed and ordered triples are counted ((0,1,1) differs from (1,0,1)), so
a(n) is the number of triples (x, y, z) with 0 <= x, y, z <= n and x XOR y XOR z = 0
(data 1, 4, 7, 16, 19, 28, 43, 64, ...; a(1) = 4 as in the entry's example).
Here floor(log(n)/log(2)) = Nat.log 2 n, the exponent of the largest power of 2 that is <= n.
The formula is stated for every n >= 1, where log(n) is defined.

Other lines of the entry used below. Comment (Thomas Baruchel, May 15 2018): This sequence seems
to be A256534(n+1)/4. Formula line of the entry itself: If b = floor(log_2(n)) is the number of
digits in the binary representation of n and c = n + 1 - 2^b, then a(n) = 2^(2*b) + 3*c^2.

What changed. The former edition stated Baruchel's formula for a(n) as printed, and it is false
at n = 1, where it gives 4^0 + 3*0^2 = 1 while a(1) = 4. The printed right-hand side is the
previous term: at n = 1, 2, 3, 4 it gives 1, 4, 7, 16, which are a(0), a(1), a(2), a(3). This
edition states the formula with the index shifted by one,
  a(n-1) = 4^floor(log(n)/log(2)) + 3*(n mod 2^floor(log(n)/log(2)))^2 for every n >= 1,
which covers every term of the sequence. In this form it agrees with the entry's own formula
line, read with b the largest exponent with 2^b <= n+1. The definition of a is unchanged.
-/

namespace OMA.S_oeis_a236305_c2

/-- a(n): the number of ordered triples (x, y, z) with x, y, z <= n and x XOR y XOR z = 0. -/
def a (n : ℕ) : ℕ :=
  ((Finset.range (n + 1) ×ˢ Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter
    (fun t => t.1 ^^^ t.2.1 ^^^ t.2.2 = 0)).card

/-- The formula of Thomas Baruchel (May 15 2018) with the index shifted: its right-hand side is
a(n-1), for every n >= 1. -/
theorem main : ∀ n : ℕ, 1 ≤ n →
    a (n - 1) = 4 ^ Nat.log 2 n + 3 * (n % 2 ^ Nat.log 2 n) ^ 2 := by
  sorry

end OMA.S_oeis_a236305_c2
