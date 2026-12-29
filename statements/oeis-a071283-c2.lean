-- corrects: oeis-a071283
import Mathlib

/-!
# OEIS A071283: Peirce numerators of order 4, with the generating function corrected

The stream follows Graham, Knuth and Patashnik, Concrete Mathematics,
second edition, exercise 64 on p. 151. At each source insertion site it
adds the new fraction and a separator in the order prescribed there.

Source: https://oeis.org/A071283
Conjecture: Colin Barker, March 29, 2017.
Credit: corrected version by @pankajarm.

The entry (offset 0, terms 0, 0, 0, 0, 1, 1, 2, 1, 2, 3, 2, 4, 3, 1, 5, 4, ...) has:
  Conjectures from Colin Barker, Mar 29 2017:
  G.f.: x^4*(x^19 + x^18 + x^17 + 2*x^16 + 2*x^15 + 3*x^14 + x^13 + 3*x^12 + 4*x^11 + 2*x^10 + 3*x^9 + 2*x^8 + x^7 + 2*x^6 + x^5 + x^4)/(x^20 - 2*x^10 + 1).
  a(n) = 2*a(n-10) - a(n-20) for n>19.

What changed. The former edition took the printed g.f. literally, with the coefficient list
of x^4 times the polynomial in parentheses. That series starts at x^8, while a(4) = 1: the
polynomial in parentheses already starts at x^4, so the factor x^4 in front is applied twice.
The g.f. that fits the terms is the polynomial in parentheses divided by (x^20 - 2*x^10 + 1).
This edition removes the 4 leading zeros of the coefficient list, which is now the list of
coefficients of the polynomial in parentheses, and changes nothing else. The recurrence part
and all definitions are those of the former edition. The sequence starts at index 0.
-/

namespace OMA.S_oeis_a071283_c2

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
  (∀ i : ℕ, (numeratorAt 4 (i + 20) : ℤ) =
    2 * (numeratorAt 4 (i + 10) : ℤ) - (numeratorAt 4 i : ℤ)) ∧
  (∀ i : ℕ, numeratorAt 4 i = gfCoeff 10
    [0, 0, 0, 0, 1, 1, 2, 1, 2, 3, 2, 4, 3, 1, 3, 2, 2, 1, 1, 1] i) := by
  sorry

end OMA.S_oeis_a071283_c2
