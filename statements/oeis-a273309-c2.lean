-- corrects: oeis-a273309
import Mathlib

/-!
# OEIS A273309

Number of active (ON, black) cells in n-th stage of growth of two-dimensional cellular automaton
defined by Rule 641, based on the 5-celled von Neumann neighborhood.

Barker's formulas, with the range of the recurrence corrected.

Source: https://oeis.org/A273309
Conjectures: Colin Barker, May 19 2016.
Credit: corrected version by @pankajarm.

Entry A273309 (offset 0, initialized with a single ON cell at stage zero), first terms
1, 4, 17, 40, 73, 112, 161, 216, 281, 352, 433, 520, ...
Formula section:
Conjectures from Colin Barker, May 19 2016: (Start)
a(n) = (-15+(-1)^n+8*n+8*n^2)/2 for n>1.
a(n) = 4*n^2+4*n-7 for n>1 and even.
a(n) = 4*n^2+4*n-8 for n>1 and odd.
a(n) = 2*a(n-1)-2*a(n-3)+a(n-4) for n>5.
G.f.: (1+2*x+9*x^2+8*x^3-4*x^5) / ((1-x)^3*(1+x)).

Initially only the origin is ON. On the whole integer plane, bit c+2s of the rule gives the
next state, where c is the central bit and s counts the four orthogonal ON neighbors.
At stage t the count is restricted to the square [-t,t]². Use the count at stage n.
The sequence starts at n = 0. Generating functions are ordinary formal power series.

What changed. The former edition stated the recurrence for n > 3. In that range it
is false: at n = 5 the right-hand side is 116, while a(5) = 112, and the former
edition was refuted. The range was a slip: the numerator of Barker's g.f. has
degree 5 and its denominator degree 4, so the g.f. gives the recurrence exactly for n > 5.
This edition states the recurrence for n > 5, which is the range the live entry prints today (formula section above).
The g.f., the closed forms and all definitions are unchanged (the former edition has CRLF line ends, this one LF).
-/

namespace OMA.S_oeis_a273309_c2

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

def a (n : ℕ) : ℤ := countOn 641 n

theorem main :
    (∀ n : ℕ, 1 < n → (a n : ℚ) = (-15 + (-1) ^ n + 8 * (n : ℚ) + 8 * (n : ℚ) ^ 2) / 2) ∧
    (∀ n : ℕ, 1 < n → n % 2 = 0 → a n = 4 * (n : ℤ) ^ 2 + 4 * (n : ℤ) - 7) ∧
    (∀ n : ℕ, 1 < n → n % 2 = 1 → a n = 4 * (n : ℤ) ^ 2 + 4 * (n : ℤ) - 8) ∧
    (∀ n : ℕ, 5 < n → a n = 2 * a (n - 1) - 2 * a (n - 3) + a (n - 4)) ∧
    (PowerSeries.mk a * ((1 - X) ^ 3 * (1 + X)) =
      1 + 2 * X + 9 * X ^ 2 + 8 * X ^ 3 - 4 * X ^ 5) := by
  sorry

end OMA.S_oeis_a273309_c2
