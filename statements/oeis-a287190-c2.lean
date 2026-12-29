-- corrects: oeis-a287190
import Mathlib

/-!
# OEIS A287190: Barker's conjectures for the diagonal (corner to origin, base 10) of Rule 253, with the range of the recurrence corrected

Binary representation of the diagonal from the corner to the origin of the n-th stage of growth
of the two-dimensional cellular automaton defined by Rule 253, based on the 5-celled von Neumann
neighborhood.

Source: https://oeis.org/A287190
Conjectures: Colin Barker, May 22 2017.
Credit: corrected version by @pankajarm.

Initially only the origin is ON. On the whole integer plane, bit c+2s of the rule gives the
next state, where c is the central bit and s counts the four orthogonal ON neighbors.
The diagonal runs from corner to origin inclusive. Its first cell is the most significant digit
in base 10.
The last line of %t extracts the central row and disagrees with the published terms.
The definition follows the diagonal in %N and the published data.
The sequence starts at n = 0. Generating functions are ordinary formal power series.

Barker's conjectures as printed in the entry:
  G.f.: (1 + 10*x - 101*x^2 + 100*x^3 + 111*x^4 - 1100*x^6) / ((1 - x)*(1 + x)*(1 - 10*x)*(1 + 10*x)).
  a(n) = 11 for n>2 and even.
  a(n) = 10*(10^n - 1)/9 for n>2 and odd.
  a(n) = 101*a(n-2) - 100*a(n-4) for n>4.

What changed. The former edition stated the recurrence as printed, for n > 4. In that range it
is false: at n = 6 the right-hand side is 1111, while a(6) = 11, and the former
edition was refuted there. The printed range is a slip: the numerator of Barker's g.f. has degree
6 and its denominator degree 4, so the g.f. gives a(n) = 101*a(n-2) - 100*a(n-4) exactly for
n > 6. This edition states the recurrence for n > 6. The g.f., the two closed forms and all
definitions are unchanged.
-/

namespace OMA.S_oeis_a287190_c2

open PowerSeries

/-- Synchronous evolution on the integer plane from one ON cell. -/
def state (r : ℕ) : ℕ → ℤ → ℤ → Bool
  | 0, x, y => decide (x = 0 ∧ y = 0)
  | t+1, x, y =>
    let s := state r t
    r.testBit ((s x y).toNat + 2 * ((s (x-1) y).toNat + (s (x+1) y).toNat +
      (s x (y-1)).toNat + (s x (y+1)).toNat))

/-- Read the diagonal from corner to origin, most significant digit first. -/
def digits (r n : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (n+1), ((state r n ((i : ℤ) - n) ((i : ℤ) - n)).toNat : ℤ) * 10 ^ (n-i)

def a (n : ℕ) : ℤ := digits 253 n

theorem main :
    (PowerSeries.mk a * ((1 - X) * (1 + X) * (1 - 10 * X) * (1 + 10 * X)) =
      1 + 10 * X - 101 * X ^ 2 + 100 * X ^ 3 + 111 * X ^ 4 - 1100 * X ^ 6) ∧
    (∀ n : ℕ, 2 < n → n % 2 = 0 → a n = 11) ∧
    (∀ n : ℕ, 2 < n → n % 2 = 1 → (a n : ℚ) = 10 * (10 ^ n - 1) / 9) ∧
    (∀ n : ℕ, 6 < n → a n = 101 * a (n - 2) - 100 * a (n - 4)) := by
  sorry

end OMA.S_oeis_a287190_c2
