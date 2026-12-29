-- corrects: oeis-a052736
import Mathlib

/-!
# A052736: factorial scaling of royal path numbers, Mathar's identity for n >= 2

Sources
- https://oeis.org/A052736 (conjecture by R. J. Mathar, Oct 16 2013)
- https://oeis.org/A006319
- https://oeis.org/A006318
Credit: corrected version by @pankajarm.

Entry A052736 (offset 0, data 0, 0, 2, 24, 384, 8160, ...):
E.g.f. [1 -3x -sqrt(1-6x+x^2) -x*(1-x-sqrt(1-6x+x^2)) ]/2.
Formula section: Conjecture: a(n) = n!*A006319(n-1). - R. J. Mathar, Oct 16 2013

In an exponential generating series the factor `n!` cancels, so a(n) = n!*A006319(n-1) says
that the coefficient of x^n in the e.g.f. of A052736 equals the coefficient of x^n in `X` times
the ordinary generating series of A006319. The square root is the formal branch with constant
coefficient one. Multiplication by two clears the displayed denominator. A006319 gives its
ordinary generating function as `(1 - X)` times the series for the large Schröder numbers
A006318, whose recurrence is used here.

What changed. The former edition stated the identity for every index at which `n - 1` is
defined, starting at n = 1, as one equality of power series. The source tables differ at n = 1:
A052736(1) is zero and A006319(0) is one, and the former edition was refuted there. This edition
states the identity for every n >= 2, coefficient by coefficient; the definitions are those of
the former edition.
-/

namespace OMA.S_oeis_a052736_c2

open Finset PowerSeries

def largeSchroeder : ℕ → ℕ
  | 0 => 1
  | n + 1 => largeSchroeder n + ∑ i : Fin (n + 1), largeSchroeder i * largeSchroeder (n - i)

noncomputable def royalSeries : PowerSeries ℚ :=
  (1 - X) * PowerSeries.mk (fun n => (largeSchroeder n : ℚ))

/-- Mathar's identity a(n) = n!*A006319(n-1) for every n ≥ 2, in generating series form. -/
theorem main : ∃ root : PowerSeries ℚ,
    constantCoeff root = 1 ∧ root ^ 2 = 1 - C 6 * X + X ^ 2 ∧
      ∀ n : ℕ, 2 ≤ n → coeff n (C 2 * X * royalSeries)
        = coeff n (1 - C 3 * X - root - X * (1 - X - root)) := by
  sorry

end OMA.S_oeis_a052736_c2
