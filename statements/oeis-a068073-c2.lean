-- corrects: oeis-a068073
import Mathlib

/-!
# A068073: Period 4 sequence [ 1, 2, 3, 2, ...]; Barry's sum with the summation index in the summand

Source: https://oeis.org/A068073 (conjecture by Paul Barry, Jan 14 2005)
Credit: corrected version by @pankajarm.

Formula line of A068073, by Paul Barry, Jan 14 2005:
  Conjecture: a(n) = Sum_{k=0..n} e^(i*Pi*(A000120(A001045(n)) - A001045(A000120(n)))), i=sqrt(-1).
A068073 has offset 0: a(n) = 1, 2, 3, 2 for n ≡ 0, 1, 2, 3 (mod 4).

What changed. The former edition stated the line literally. As printed, the summand
e^(i*Pi*(A000120(A001045(n)) - A001045(A000120(n)))) does not contain the summation index k, so
the sum is n+1 times a sign; it fails at n = 3 (the sum is -4 while a(3) = 2), and the former
edition was refuted there. A sum over k = 0..n is meant to have k in its summand. This edition
writes k in place of n inside the summand:
  a(n) = Sum_{k=0..n} e^(i*Pi*(A000120(A001045(k)) - A001045(A000120(k)))) for every n >= 0.
The definitions are those of the former edition. The identity is stated in the complex numbers,
with Complex.exp, Complex.I and Real.pi.

The referenced sequences, by their own entries' definitions:
* A000120 (offset 0): the number of 1's in the binary expansion of n.
* A001045 (offset 0), the Jacobsthal numbers: a(0) = 0, a(1) = 1, a(n) = a(n-1) + 2*a(n-2).
-/

namespace OMA.S_oeis_a068073_c2

/-- A068073(n): the period 4 sequence 1, 2, 3, 2, 1, 2, 3, 2, ... (offset 0). -/
def a (n : ℕ) : ℕ := if n % 4 = 0 then 1 else if n % 4 = 2 then 3 else 2

/-- A000120(n): the number of 1's in the binary expansion of n. -/
def a000120 (n : ℕ) : ℕ := (Nat.digits 2 n).count 1

/-- A001045: the Jacobsthal numbers, a(0) = 0, a(1) = 1, a(n) = a(n-1) + 2*a(n-2). -/
def a001045 : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | (n + 2) => a001045 (n + 1) + 2 * a001045 n

/-- The conjecture with the summation index in the summand:
a(n) = Sum_{k=0..n} e^(i*Pi*(A000120(A001045(k)) - A001045(A000120(k)))). -/
theorem main : ∀ n : ℕ, (a n : ℂ) = ∑ k ∈ Finset.range (n + 1),
    Complex.exp (Complex.I * Real.pi *
      ((a000120 (a001045 k) : ℂ) - (a001045 (a000120 k) : ℂ))) := by
  sorry

end OMA.S_oeis_a068073_c2
