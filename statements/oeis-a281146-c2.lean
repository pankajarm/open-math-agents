-- corrects: oeis-a281146
import Mathlib

/-!
# A281146: Binary representation of the x-axis, from the origin to the right edge, of the n-th stage of growth of the two-dimensional cellular automaton defined by Rule 515, based on the 5-celled von Neumann neighborhood; Barker's conjectures, with the range of the recurrence corrected.

Source: https://oeis.org/A281146 (OEIS Foundation, CC BY-SA 4.0).
Conjectures: Colin Barker, Feb 22 2017.
Credit: corrected version by @pankajarm.

Stage zero has one ON cell at the origin. The rule updates the whole integer plane
using bit c + 2s, with s the sum of the four orthogonal neighbors and c the center.
The x-axis is read in base 10 with the origin most significant.
The sequence starts at index 0. The ordinary generating function is cross-multiplied in ℤ⟦X⟧.

Barker's conjectures as printed in the entry:
  a(n) = 100*(10^n - 1) / 99 for n>1 and even.
  a(n) = 100*(10^n - 10) / 99 for n>1 and odd.
  a(n) = 10*a(n-1) + a(n-2) - 10*a(n-3) for n>2.
  G.f.: (1 - x^2 + 100*x^4) / ((1 - x)*(1 + x)*(1 - 10*x)).

What changed. The former edition stated the recurrence as printed, for n > 2. In that range it
is false: at n = 4 the right-hand side is 10*1000 + 100 - 10*10 = 10000, while a(4) = 10100,
and the former edition was refuted there. The printed range is a slip: the numerator of Barker's
g.f. has degree 4 and its denominator degree 3, so the g.f. gives the recurrence exactly for
n > 4. This edition states the recurrence for n > 4 (it also happens to hold at n = 3, which is
not stated here). The two closed forms, the g.f. and all definitions are unchanged.
-/

namespace OMA.S_oeis_a281146_c2

open PowerSeries

def state : ℕ → ℤ → ℤ → Bool
  | 0, x, y => decide (x = 0 ∧ y = 0)
  | n + 1, x, y => Nat.testBit 515 ((state n x y).toNat + 2 *
      ((state n (x - 1) y).toNat + (state n (x + 1) y).toNat +
       (state n x (y - 1)).toNat + (state n x (y + 1)).toNat))

def a (n : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (n + 1), ((state n (j : ℤ) 0).toNat : ℤ) * 10 ^ (n - j)

theorem main :
    (∀ n : ℕ, 1 < n → n % 2 = 0 → (a n : ℚ) = 100 * (10 ^ n - 1) / 99) ∧
    (∀ n : ℕ, 1 < n → n % 2 = 1 → (a n : ℚ) = 100 * (10 ^ n - 10) / 99) ∧
    (∀ n : ℕ, 4 < n → a n = 10 * a (n - 1) + a (n - 2) - 10 * a (n - 3)) ∧
    (PowerSeries.mk a * ((1 - X) * (1 + X) * (1 - 10 * X)) =
      (1 - X ^ 2 + 100 * X ^ 4 : PowerSeries ℤ)) := by
  sorry

end OMA.S_oeis_a281146_c2
