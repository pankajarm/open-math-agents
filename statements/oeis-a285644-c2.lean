-- corrects: oeis-a285644
import Mathlib

/-!
# OEIS A285644: Barker's formulas for a diagonal of Rule 65, with the range of the recurrence corrected

Binary representation of the diagonal from the origin to the corner of the n-th stage of growth
of the two-dimensional cellular automaton defined by Rule 65, based on the 5-celled von Neumann
neighborhood.

Source: https://oeis.org/A285644
Conjectures: Colin Barker, Apr 24 2017.
Credit: corrected version by @pankajarm.

Entry A285644 (offset 0, initialized with a single ON cell at stage zero), first terms
1, 1, 100, 11, 10000, 1111, 1100000, 111111, 110000000, ...
Formula section:
Conjectures from Colin Barker, Apr 24 2017: (Start)
G.f.: (1 + x - x^2 - 90*x^3 + 100*x^5 + 100000*x^6 - 100000*x^8) / ((1 - x)*(1 + x)*(1 - 10*x)*(1 + 10*x)).
a(n) = 11*10^(n-1) for n>4 and even.
a(n) = (10^n - 10)/90 for n>4 and odd.
a(n) = 101*a(n-2) - 100*a(n-4) for n>3.

Initially only the origin is ON. On the whole integer plane, bit c+2s of the rule gives the
next state, where c is the central bit and s counts the four orthogonal ON neighbors.
The diagonal runs from origin to corner inclusive. Its first cell is the most significant digit
in base 10.
The last line of %t extracts the central row and disagrees with the published terms.
The definition follows the diagonal in %N and the published data.
The sequence starts at n = 0. Generating functions are ordinary formal power series.

What changed. The former edition stated the recurrence as printed, for n > 3. In that range it
is false: at n = 5 it gives 101*11 - 100*1 = 1011, while a(5) = 1111, and the
former edition was refuted there. The printed range is a slip: the numerator of Barker's g.f. has
degree 8 and its denominator degree 4, so the g.f. gives a(n) = 101*a(n-2) - 100*a(n-4) exactly
for n > 8 (the recurrence also fails at n = 6 and n = 8). This edition states the recurrence for
n > 8. The g.f., the two closed forms and all definitions are unchanged.
-/

namespace OMA.S_oeis_a285644_c2

open PowerSeries

/-- Synchronous evolution on the integer plane from one ON cell. -/
def state (r : ℕ) : ℕ → ℤ → ℤ → Bool
  | 0, x, y => decide (x = 0 ∧ y = 0)
  | t+1, x, y =>
    let s := state r t
    r.testBit ((s x y).toNat + 2 * ((s (x-1) y).toNat + (s (x+1) y).toNat +
      (s x (y-1)).toNat + (s x (y+1)).toNat))

/-- Read the diagonal from origin to corner, most significant digit first. -/
def digits (r n : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (n+1), ((state r n (i : ℤ) (i : ℤ)).toNat : ℤ) * 10 ^ (n-i)

def a (n : ℕ) : ℤ := digits 65 n

theorem main :
    (PowerSeries.mk a * ((1 - X) * (1 + X) * (1 - 10 * X) * (1 + 10 * X)) =
      1 + X - X ^ 2 - 90 * X ^ 3 + 100 * X ^ 5 + 100000 * X ^ 6 - 100000 * X ^ 8) ∧
    (∀ n : ℕ, 4 < n → n % 2 = 0 → a n = 11 * 10 ^ (n - 1)) ∧
    (∀ n : ℕ, 4 < n → n % 2 = 1 → (a n : ℚ) = (10 ^ n - 10) / 90) ∧
    (∀ n : ℕ, 8 < n → a n = 101 * a (n - 2) - 100 * a (n - 4)) := by
  sorry

end OMA.S_oeis_a285644_c2
