-- corrects: oeis-a270008
import Mathlib

/-!
# OEIS A270008

Partial sums of the number of active (ON, black) cells in n-th stage of growth of two-
dimensional cellular automaton defined by Rule 5, based on the 5-celled von Neumann
neighborhood.

Barker's formulas, with the range of the recurrence corrected.

Source: https://oeis.org/A270008
Conjectures: Colin Barker, Mar 09 2016.
Credit: corrected version by @pankajarm.

Entry A270008 (offset 0, initialized with a single ON cell at stage zero), first terms
1, 9, 9, 58, 58, 179, 179, 404, 404, 765, 765, 1294, ...
Formula section:
Conjectures from Colin Barker, Mar 09 2016: (Start)
a(n) = (9-9*(-1)^n+(22-24*(-1)^n)*n-12*(-2+(-1)^n)*n^2+8*n^3)/12 for n>0.
a(n) = (4*n^3+6*n^2-n)/6 for n>0 and even.
a(n) = (4*n^3+18*n^2+23*n+9)/6 for n>0 and odd.
a(n) = a(n-1)+3*a(n-2)-3*a(n-3)-3*a(n-4)+3*a(n-5)+a(n-6)-a(n-7).
G.f.: (1+8*x-3*x^2+25*x^3+3*x^4-2*x^5-x^6+x^7) / ((1-x)^4*(1+x)^3).

Initially only the origin is ON. On the whole integer plane, bit c+2s of the rule gives the
next state, where c is the central bit and s counts the four orthogonal ON neighbors.
At stage t the count is restricted to the square [-t,t]². Sum the counts from stage zero through
n inclusive. The recurrence is stated for n > 7 (see What changed).
The sequence starts at n = 0. Generating functions are ordinary formal power series.

What changed. The entry prints the recurrence without a range, and the former edition stated it for
n > 6, the first index at which all seven earlier terms exist. In that range it is false: at
n = 7 the right-hand side is 403, while a(7) = 404, and the former edition was refuted
there. The numerator of Barker's g.f. has degree 7 and its denominator degree 7, so the g.f.
gives the recurrence exactly for n > 7. This edition states the recurrence for n > 7. The g.f.,
the closed forms and all definitions are unchanged (the former edition has CRLF line ends, this one LF).
-/

namespace OMA.S_oeis_a270008_c2

open PowerSeries

/-- Synchronous evolution on the integer plane from one ON cell. -/
def state (r : ℕ) : ℕ → ℤ → ℤ → Bool
  | 0, x, y => decide (x = 0 ∧ y = 0)
  | t+1, x, y =>
    let s := state r t
    r.testBit ((s x y).toNat + 2 * ((s (x-1) y).toNat + (s (x+1) y).toNat +
      (s x (y-1)).toNat + (s x (y+1)).toNat))

/-- Number of ON cells in the central square at time t. -/
def countOn (r t : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (2*t+1), ∑ j ∈ Finset.range (2*t+1),
    ((state r t ((i : ℤ) - t) ((j : ℤ) - t)).toNat : ℤ)

def a (n : ℕ) : ℤ := ∑ j ∈ Finset.range (n+1), countOn 5 j

theorem main :
    (∀ n : ℕ, 0 < n → (a n : ℚ) = (9 - 9 * (-1) ^ n + (22 - 24 * (-1) ^ n) * (n : ℚ) - 12 * (-2 + (-1) ^ n)
      * (n : ℚ) ^ 2 + 8 * (n : ℚ) ^ 3) / 12) ∧
    (∀ n : ℕ, 0 < n → n % 2 = 0 → (a n : ℚ) = (4 * (n : ℚ) ^ 3 + 6 * (n : ℚ) ^ 2 - (n : ℚ)) / 6) ∧
    (∀ n : ℕ, 0 < n → n % 2 = 1 → (a n : ℚ) = (4 * (n : ℚ) ^ 3 + 18 * (n : ℚ) ^ 2 + 23 * (n : ℚ) + 9) / 6) ∧
    (∀ n : ℕ, 7 < n → a n = a (n - 1) + 3 * a (n - 2) - 3 * a (n - 3) - 3 * a (n - 4) + 3 * a (n - 5) + a (n
      - 6) - a (n - 7)) ∧
    (PowerSeries.mk a * ((1 - X) ^ 4 * (1 + X) ^ 3) =
      1 + 8 * X - 3 * X ^ 2 + 25 * X ^ 3 + 3 * X ^ 4 - 2 * X ^ 5 - X ^ 6 + X ^ 7) := by
  sorry

end OMA.S_oeis_a270008_c2
