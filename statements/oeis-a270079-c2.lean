-- corrects: oeis-a270079
import Mathlib

/-!
# A270079: Number of active (ON, black) cells in n-th stage of growth of two-dimensional cellular automaton defined by Rule 62, based on the 5-celled von Neumann neighborhood.

Source: https://oeis.org/A270079 (OEIS Foundation, CC BY-SA 4.0).
Conjectures: Colin Barker, Mar 10 2016.
Credit: corrected version by @pankajarm.

Stage zero has one ON cell at the origin. The rule updates the whole integer plane
using bit c + 2s, with s the sum of the four orthogonal neighbors and c the center.
The count uses the square [-n,n] by [-n,n] at each stage.
The sequence starts at index 0. The ordinary generating function is cross-multiplied in ℤ⟦X⟧.

Barker's conjectures as printed in the entry:
  a(n) = a(n-1)+a(n-2)-a(n-3)+a(n-4)-a(n-5)-a(n-6)+a(n-7) for n>10.
  G.f.: (1+4*x+6*x^2+4*x^3+4*x^4+6*x^6-12*x^7-x^8+4*x^9+4*x^10-4*x^12) / ((1-x)^3*(1+x)^2*(1+x^2)).

What changed. The former edition stated the recurrence as printed, for n > 10. In that range it
is false: at n = 12 the right-hand side is 208, while a(12) = 204. The printed
range is a slip: the numerator of Barker's g.f. has degree 12 and its denominator degree 7, so
the g.f. gives the recurrence exactly for n > 12; n = 12 is the only failure (it holds at
n = 11). This edition states the recurrence for n > 12. The g.f. and all definitions are
unchanged (the former edition has CRLF line ends, this one LF).

Earlier work. @wuyuml's review issue #182757 (2026-12-02) gives a full written proof: an explicit
description of the configuration at every stage, the count a(n) for every n, and from it Barker's
generating function and the recurrence for n > 12. It follows the earlier review on PR #26738 and
issue #148102, which found the failure at n = 12. That issue holds no Lean code. The corrected range
is not claimed as new; only this Lean statement and its Lean proof are claimed.
-/

namespace OMA.S_oeis_a270079_c2

open PowerSeries

def state : ℕ → ℤ → ℤ → Bool
  | 0, x, y => decide (x = 0 ∧ y = 0)
  | n + 1, x, y => Nat.testBit 62 ((state n x y).toNat + 2 *
      ((state n (x - 1) y).toNat + (state n (x + 1) y).toNat +
       (state n x (y - 1)).toNat + (state n x (y + 1)).toNat))

def a (n : ℕ) : ℤ :=
  (((Finset.range (2 * n + 1) ×ˢ Finset.range (2 * n + 1)).filter fun p : ℕ × ℕ =>
    state n ((p.1 : ℤ) - n) ((p.2 : ℤ) - n)).card : ℤ)

theorem main :
    (∀ n : ℕ, 12 < n → a n = ((((((a (n - 1) + a (n - 2)) - a (n - 3)) + a (n - 4)) - a (n - 5)) - a (n - 6)) + a (n - 7))) ∧
    (PowerSeries.mk a * ((1 - X) ^ 3 * (1 + X) ^ 2 * (1 + X ^ 2)) =
      (1 + 4 * X + 6 * X ^ 2 + 4 * X ^ 3 + 4 * X ^ 4 + 6 * X ^ 6 - 12 * X ^ 7 - X ^ 8 + 4 * X ^ 9 + 4 * X ^ 10 - 4 * X ^ 12 : PowerSeries ℤ)) := by
  sorry

end OMA.S_oeis_a270079_c2
