-- corrects: oeis-a272564
import Mathlib

/-!
# A272564: Number of active (ON, black) cells in n-th stage of growth of two-dimensional cellular automaton defined by Rule 501, based on the 5-celled von Neumann neighborhood.

Barker's formulas, with the range of the recurrence corrected.

Source: https://oeis.org/A272564 (OEIS Foundation, CC BY-SA 4.0).
Conjectures: Colin Barker, May 03 2016.
Credit: corrected version by @pankajarm.

Entry A272564 (offset 0, initialized with a single ON cell at stage zero), first terms
1, 8, 5, 44, 13, 112, 25, 208, 37, 340, 49, 504, ...
Formula section:
Conjectures from Colin Barker, May 03 2016: (Start)
a(n) = (-13-9*(-1)^n+4*(2+(-1)^n)*n-4*(-1+(-1)^n)*n^2)/2 for n>5.
a(n) = 6*n-11 for n>5 and even.
a(n) = 4*n^2+2*n-2 for n>5 and odd.
a(n) = 3*a(n-2)-3*a(n-4)+a(n-6) for n>5.
G.f.: (1+8*x+2*x^2+20*x^3+x^4+4*x^5-4*x^7-4*x^8+8*x^9-4*x^11) / ((1-x)^3*(1+x)^3).

Stage zero has one ON cell at the origin. The rule updates the whole integer plane
using bit c + 2s, with s the sum of the four orthogonal neighbors and c the center.
The count uses the square [-n,n] by [-n,n] at each stage.
The sequence starts at index 0. The ordinary generating function is cross-multiplied in ℤ⟦X⟧.

What changed. The former edition stated the recurrence as printed, for n > 5. In that range it
is false: at n = 7 the right-hand side is 212, while a(7) = 208, and the former
edition was refuted. The printed range is a slip: the numerator of Barker's g.f. has degree 11
and its denominator degree 6, so the g.f. gives
a(n) = 3*a(n-2)-3*a(n-4)+a(n-6)
exactly for n > 11, and the recurrence still fails at n = 11. This edition states the recurrence
for n > 11. The g.f., the closed forms and all definitions are unchanged.
-/

namespace OMA.S_oeis_a272564_c2

open PowerSeries

def state : ℕ → ℤ → ℤ → Bool
  | 0, x, y => decide (x = 0 ∧ y = 0)
  | n + 1, x, y => Nat.testBit 501 ((state n x y).toNat + 2 *
      ((state n (x - 1) y).toNat + (state n (x + 1) y).toNat +
       (state n x (y - 1)).toNat + (state n x (y + 1)).toNat))

def a (n : ℕ) : ℤ :=
  (((Finset.range (2 * n + 1) ×ˢ Finset.range (2 * n + 1)).filter fun p : ℕ × ℕ =>
    state n ((p.1 : ℤ) - n) ((p.2 : ℤ) - n)).card : ℤ)

theorem main :
    (∀ n : ℕ, 5 < n → (a n : ℚ) = ((-13) - 9 * (-1) ^ n + 4 * (2 + (-1) ^ n) * (n : ℚ) - 4 * ((-1) + (-1) ^ n) * (n : ℚ) ^ 2) / 2) ∧
    (∀ n : ℕ, 5 < n → n % 2 = 0 → a n = 6 * (n : ℤ) - 11) ∧
    (∀ n : ℕ, 5 < n → n % 2 = 1 → a n = 4 * (n : ℤ) ^ 2 + 2 * (n : ℤ) - 2) ∧
    (∀ n : ℕ, 11 < n → a n = 3 * a (n - 2) - 3 * a (n - 4) + a (n - 6)) ∧
    (PowerSeries.mk a * ((1 - X) ^ 3 * (1 + X) ^ 3) =
      (1 + 8 * X + 2 * X ^ 2 + 20 * X ^ 3 + X ^ 4 + 4 * X ^ 5 - 4 * X ^ 7 - 4 * X ^ 8 + 8 * X ^ 9
       - 4 * X ^ 11 : PowerSeries ℤ)) := by
  sorry

end OMA.S_oeis_a272564_c2
