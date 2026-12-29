-- corrects: oeis-a270086
import Mathlib

/-!
# A270086: First differences of number of active (ON, black) cells in n-th stage of growth of two-dimensional cellular automaton defined by 'Rule 65', based on the 5-celled von Neumann neighborhood; Barker's conjectures, with the range of the recurrence corrected.

Source: https://oeis.org/A270086
Credit: corrected version by @pankajarm.

Conjectures from Colin Barker, Mar 11 2016, stated below as one conjunction:
* a(n) = 2+(-1)^n+4*n+4*(-1)^n*n^2 for n>4.
* a(n) = 4*n^2+4*n+3 for n>4 and even.
* a(n) = -4*n^2+4*n+1 for n>4 and odd.
* a(n) = -a(n-1)+2*a(n-2)+2*a(n-3)-a(n-4)-a(n-5) for n>7. (This is the printed range; the statement below uses n>9, see What changed.)
* G.f.: (3+4*x+26*x^2-4*x^3-x^4+4*x^5+4*x^6-8*x^7+4*x^9) / ((1-x)^2*(1+x)^3).

Conventions (as in Wolfram's numbering and the OEIS program, and as in the merged statement of A270683):
the automaton runs on the integer lattice Z^2, starting from one ON cell at (0, 0) on an all-OFF background,
and the rule is applied to every cell at each step: the new value of a cell is bit c + 2s of the code, where
c is its old value and s the number of ON cells among its four neighbours. `onCount 65 t` is the number of ON
cells in the square [-t, t] x [-t, t] after t steps (the n-th term of A269782). Offset 0.
The definition below reproduces every term listed in the OEIS entry.

What changed. The former edition stated the recurrence as printed, for n > 7. In that range it
is false: at n = 9 the right-hand side is -291, while a(9) = -287, and the former edition
was refuted there. The printed range is a slip: the numerator of Barker's g.f. has degree 9 and
its denominator degree 5, so the g.f. gives the recurrence exactly for n > 9. This edition states
the recurrence for n > 9. The three closed forms, the g.f. and all definitions are unchanged.
-/

namespace OMA.S_oeis_a270086_c2

/-- `cell code t i j` is the value of the cell at `(i, j)` after `t` steps. -/
def cell (code : ℕ) : ℕ → ℤ → ℤ → Bool
  | 0 => fun i j => decide (i = 0 ∧ j = 0)
  | t + 1 => fun i j => code.testBit ((cell code t i j).toNat + 2 * ((cell code t (i + 1) j).toNat +
      (cell code t (i - 1) j).toNat + (cell code t i (j + 1)).toNat + (cell code t i (j - 1)).toNat))

/-- The number of ON cells in the square `[-t, t] × [-t, t]` after `t` steps. -/
def onCount (code t : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (2 * t + 1), ∑ j ∈ Finset.range (2 * t + 1),
    if cell code t ((i : ℤ) - t) ((j : ℤ) - t) then 1 else 0

/-- A270086(n). -/
def a (n : ℕ) : ℤ :=
  (onCount 65 (n + 1) : ℤ) - onCount 65 n

open PowerSeries in
theorem main :
    (∀ n : ℕ, 4 < n → (a n : ℚ) = 2 + (-1) ^ n + 4 * n + 4 * (-1) ^ n * n ^ 2) ∧
    (∀ n : ℕ, 4 < n → Even n → (a n : ℚ) = 4 * n ^ 2 + 4 * n + 3) ∧
    (∀ n : ℕ, 4 < n → Odd n → (a n : ℚ) = -4 * n ^ 2 + 4 * n + 1) ∧
    (∀ n : ℕ, 9 < n → (a n : ℚ) = -a (n - 1) + 2 * a (n - 2) + 2 * a (n - 3) - a (n - 4) - a (n - 5)) ∧
    (PowerSeries.mk (fun n => (a n : ℚ)) * ((1 - X)^2 * (1 + X)^3 : PowerSeries ℚ) = 3 + 4 * X + 26 * X ^ 2 - 4 * X ^ 3 - X ^ 4 + 4 * X ^ 5 + 4 * X ^ 6 - 8 * X ^ 7 + 4 * X ^ 9) := by
  sorry

end OMA.S_oeis_a270086_c2
