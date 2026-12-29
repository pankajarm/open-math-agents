-- corrects: oeis-a285613
import Mathlib

/-!
# A285613: Binary representation of the diagonal from the origin to the corner of the n-th stage of growth of the two-dimensional cellular automaton defined by Rule 62, based on the 5-celled von Neumann neighborhood.

Source: https://oeis.org/A285613 (OEIS Foundation, CC BY-SA 4.0).
Conjectures: Colin Barker, Apr 23 2017.
Credit: corrected version by @pankajarm.

Stage zero has one ON cell at the origin. The rule updates the whole integer plane
using bit c + 2s, with s the sum of the four orthogonal neighbors and c the center.
The last line of the OEIS %t program extracts the center row, which disagrees with the published terms.
This definition follows the diagonal specified by %N and confirmed by the data.
The diagonal is read in base 10 with the origin most significant.
The sequence starts at index 0. The ordinary generating function is cross-multiplied in ℤ⟦X⟧.

Barker's conjectures as printed in the entry:
  G.f.: (1 - 100*x^2 + 1000*x^4) / ((1 - 10*x)*(1 - 10*x^2)).
  a(n) = (10^n - 10^(n/2)) / 9 for n>1 and even.
  a(n) = (10^n - 10^(n/2+1/2)) / 9 for n>1 and odd.
  a(n) = 10*a(n-1) + 10*a(n-2) - 100*a(n-3) for n>2.

What changed. The former edition stated the recurrence as printed, for n > 2. In that range it
is false: at n = 4 the right-hand side is 100, while a(4) = 1100. The printed range is
a slip: the numerator of Barker's g.f. has degree 4 and its denominator degree 3, so the g.f.
gives the recurrence exactly for n > 4; n = 4 is the only failure (it holds at n = 3). This
edition states the recurrence for n > 4. The g.f., the two closed forms and all definitions are
unchanged (the former edition has CRLF line ends, this one LF).
-/

namespace OMA.S_oeis_a285613_c2

open PowerSeries

def state : ℕ → ℤ → ℤ → Bool
  | 0, x, y => decide (x = 0 ∧ y = 0)
  | n + 1, x, y => Nat.testBit 62 ((state n x y).toNat + 2 *
      ((state n (x - 1) y).toNat + (state n (x + 1) y).toNat +
       (state n x (y - 1)).toNat + (state n x (y + 1)).toNat))

def a (n : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (n + 1), ((state n (j : ℤ) (j : ℤ)).toNat : ℤ) * 10 ^ (n - j)

theorem main :
    (PowerSeries.mk a * ((1 - 10 * X) * (1 - 10 * X ^ 2)) =
      (1 - 100 * X ^ 2 + 1000 * X ^ 4 : PowerSeries ℤ)) ∧
    (∀ n : ℕ, 1 < n → n % 2 = 0 → (a n : ℚ) = (10 ^ n - 10 ^ (n / 2)) / 9) ∧
    (∀ n : ℕ, 1 < n → n % 2 = 1 → (a n : ℚ) = (10 ^ n - 10 ^ ((n + 1) / 2)) / 9) ∧
    (∀ n : ℕ, 4 < n → a n = 10 * a (n - 1) + 10 * a (n - 2) - 100 * a (n - 3)) := by
  sorry

end OMA.S_oeis_a285613_c2
