-- corrects: oeis-a273312
import Mathlib

/-!
# OEIS A273312

First differences of number of active (ON, black) cells in n-th stage of growth of two-
dimensional cellular automaton defined by Rule 641, based on the 5-celled von Neumann
neighborhood.

Barker's formulas, with the range of the recurrence corrected.

Source: https://oeis.org/A273312
Conjectures: Colin Barker, May 19 2016.
Credit: corrected version by @pankajarm.

Entry A273312 (offset 0, initialized with a single ON cell at stage zero), first terms
3, 13, 23, 33, 39, 49, 55, 65, 71, 81, 87, 97, ...
Formula section:
Conjectures from Colin Barker, May 19 2016: (Start)
a(n) = 8-(-1)^n+8*n for n>1.
a(n) = 8*n+7 for n>1 and even.
a(n) = 8*n+9 for n>1 and odd.
a(n) = a(n-1)+a(n-2)-a(n-3) for n>2.
G.f.: (3+10*x+7*x^2-4*x^4) / ((1-x)^2*(1+x)).

Initially only the origin is ON. On the whole integer plane, bit c+2s of the rule gives the
next state, where c is the central bit and s counts the four orthogonal ON neighbors.
At stage t the count is restricted to the square [-t,t]². Take the count at stage n+1 minus the
count at n.
The sequence starts at n = 0. Generating functions are ordinary formal power series.

What changed. The former edition stated the recurrence as printed, for n > 2. In that range it
is false: at n = 4 the right-hand side is 43, while a(4) = 39, and the former
edition was refuted. The printed range is a slip: the numerator of Barker's g.f. has
degree 4 and its denominator degree 3, so the g.f. gives the recurrence exactly for n > 4.
This edition states the recurrence for n > 4.
The g.f., the closed forms and all definitions are unchanged (the former edition has CRLF line ends, this one LF).
-/

namespace OMA.S_oeis_a273312_c2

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

def a (n : ℕ) : ℤ := countOn 641 (n+1) - countOn 641 n

theorem main :
    (∀ n : ℕ, 1 < n → a n = 8 - (-1) ^ n + 8 * (n : ℤ)) ∧
    (∀ n : ℕ, 1 < n → n % 2 = 0 → a n = 8 * (n : ℤ) + 7) ∧
    (∀ n : ℕ, 1 < n → n % 2 = 1 → a n = 8 * (n : ℤ) + 9) ∧
    (∀ n : ℕ, 4 < n → a n = a (n - 1) + a (n - 2) - a (n - 3)) ∧
    (PowerSeries.mk a * ((1 - X) ^ 2 * (1 + X)) =
      3 + 10 * X + 7 * X ^ 2 - 4 * X ^ 4) := by
  sorry

end OMA.S_oeis_a273312_c2
