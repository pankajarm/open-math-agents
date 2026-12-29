-- corrects: oeis-a071281
import Mathlib

/-!
# OEIS A071281: Peirce numerators of order 3, with the generating function corrected

The stream follows Graham, Knuth and Patashnik, Concrete Mathematics,
second edition, exercise 64 on p. 151. At each source insertion site it
adds the new fraction and a separator in the order prescribed there.

Source: https://oeis.org/A071281
Conjecture: Colin Barker, March 29, 2017.
Credit: corrected version by @pankajarm.

The entry (offset 0, terms 0, 0, 0, 1, 1, 2, 2, 3, 1, 4, 3, 5, 4, 6, 2, 7, 5, 8, ...) has:
  Conjectures from Colin Barker, Mar 29 2017:
  G.f.: x^3*(x^11 + x^10 + 2*x^9 + x^8 + 3*x^7 + 2*x^6 + 2*x^5 + x^4 + x^3)/(x^12 - 2*x^6 + 1).
  a(n) = 2*a(n-6) - a(n-12) for n>11.

What changed. The former edition took the printed g.f. literally, with the coefficient list
of x^3 times the polynomial in parentheses. That series starts at x^6, while a(3) = 1: the
polynomial in parentheses already starts at x^3, so the factor x^3 in front is applied twice.
The g.f. that fits the terms is
  (x^11 + x^10 + 2*x^9 + x^8 + 3*x^7 + 2*x^6 + 2*x^5 + x^4 + x^3)/(x^12 - 2*x^6 + 1),
for example a(9) = 2 + 2*1 = 4 and a(11) = 1 + 2*2 = 5. This edition removes the three leading
zeros of the coefficient list, which is now the list of coefficients of the polynomial in
parentheses, and changes nothing else. The recurrence part and all definitions are those of
the former edition. The sequence starts at index 0.
-/

namespace OMA.S_oeis_a071281_c2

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
  (∀ i : ℕ, (numeratorAt 3 (i + 12) : ℤ) =
    2 * (numeratorAt 3 (i + 6) : ℤ) - (numeratorAt 3 i : ℤ)) ∧
  (∀ i : ℕ, numeratorAt 3 i = gfCoeff 6
    [0, 0, 0, 1, 1, 2, 2, 3, 1, 2, 1, 1] i) := by
  sorry

end OMA.S_oeis_a071281_c2
