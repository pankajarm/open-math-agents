-- corrects: oeis-a071287
import Mathlib

/-!
# OEIS A071287: Peirce numerators of order 6, with the generating function corrected

The stream follows Graham, Knuth and Patashnik, Concrete Mathematics,
second edition, exercise 64 on p. 151. At each source insertion site it
adds the new fraction and a separator in the order prescribed there.

Source: https://oeis.org/A071287
Conjecture: Colin Barker, March 29, 2017.
Credit: corrected version by @pankajarm.

The entry (offset 0, terms 0, 0, 0, 0, 0, 0, 1, 1, 1, 2, 1, 2, 2, 3, 1, 3, 4, 2, 3, 4, 5, 2, 4, 6, 5, 3, 1, ...) has:
  Conjectures from Colin Barker, Mar 29 2017:
  G.f.: x^6*(x^41 + x^40 + x^39 + x^38 + 2*x^37 + 2*x^36 + x^35 + 3*x^34 + 2*x^33 + 3*x^32 + 2*x^31 + 4*x^30 + 3*x^29 + 4*x^28 + 5*x^27 + x^26 + 3*x^25 + 5*x^24 + 6*x^23 + 4*x^22 + 2*x^21 + 5*x^20 + 4*x^19 + 3*x^18 + 2*x^17 + 4*x^16 + 3*x^15 + x^14 + 3*x^13 + 2*x^12 + 2*x^11 + x^10 + 2*x^9 + x^8 + x^7 + x^6)/(x^42 - 2*x^21 + 1).
  a(n) = 2*a(n-21) - a(n-42) for n>41.

What changed. The former edition took the printed g.f. literally, with the coefficient list
of x^6 times the polynomial in parentheses. That series starts at x^12, while a(6) = 1: the
polynomial in parentheses already starts at x^6, so the factor x^6 in front is applied twice.
The g.f. that fits the terms is the polynomial in parentheses divided by (x^42 - 2*x^21 + 1).
This edition removes the 6 leading zeros of the coefficient list, which is now the list of
coefficients of the polynomial in parentheses, and changes nothing else. The recurrence part
and all definitions are those of the former edition. The sequence starts at index 0.
-/

namespace OMA.S_oeis_a071287_c2

inductive Symbol where
  | frac (num den : ℕ)
  | sep
  deriving DecidableEq

/-- Insert the two new symbols into each block of n old symbols. -/
def expandStream (n : ℕ) (old : ℕ → Symbol) (i : ℕ) : Symbol :=
  let q := i / (n + 2)
  let r := i % (n + 2)
  let j := (q + 1) * n
  if r + 1 < n then
    old (q * n + r)
  else if r + 1 = n then
    if j % 2 = 1 then Symbol.frac q (n + 1) else old (j - 1)
  else if r = n then
    if j % 2 = 1 then Symbol.sep else Symbol.frac q (n + 1)
  else
    old (j - 1)

/-- The infinite token stream defined by the original Peirce insertion rule. -/
def peirce : ℕ → ℕ → Symbol
  | 0, _ => Symbol.sep
  | 1, i => if i % 2 = 0 then Symbol.frac (i / 2) 1 else Symbol.sep
  | n + 2, i => expandStream (n + 1) (peirce (n + 1)) i

/-- Fraction numerators at even zero-based positions. -/
def numeratorAt (n i : ℕ) : ℕ :=
  match peirce n (2 * i) with
  | Symbol.frac a _ => a
  | Symbol.sep => 0

/-- Coefficient of p(x)/(1 - x^period)^2 using the geometric-series expansion. -/
def gfCoeff (period : ℕ) (p : List ℕ) (i : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (i + 1), p[k]! *
    (if (i - k) % period = 0 then (i - k) / period + 1 else 0)

theorem main :
  (∀ i : ℕ, (numeratorAt 6 (i + 42) : ℤ) =
    2 * (numeratorAt 6 (i + 21) : ℤ) - (numeratorAt 6 i : ℤ)) ∧
  (∀ i : ℕ, numeratorAt 6 i = gfCoeff 21
    [0, 0, 0, 0, 0, 0, 1, 1, 1, 2, 1, 2, 2, 3, 1, 3, 4, 2, 3, 4, 5, 2, 4, 6, 5, 3, 1, 5, 4, 3, 4, 2, 3, 2, 3, 1, 2, 2, 1, 1, 1, 1] i) := by
  sorry

end OMA.S_oeis_a071287_c2
