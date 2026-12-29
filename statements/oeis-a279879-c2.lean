-- corrects: oeis-a279879
import Mathlib

/-!
# The x-axis of the two-dimensional cellular automaton Rule 213: Barker's generating function

Source: https://oeis.org/A279879
Credit: @pankajarm

The entry starts with a single ON cell on the square grid and applies Rule 213 on the 5-celled von Neumann
neighborhood. `a(n)` is the number whose binary digits are the cells of the x-axis of stage `n`, read from
the left edge `(-n, 0)` to the origin `(0, 0)`. Colin Barker (Dec 22 2016) conjectured

1. `a(n) = 7 a(n-2) - 14 a(n-4) + 8 a(n-6)` for `n > 6`;
2. the generating function of `a` is
   `(1 + 2x - 5x^2 - 2x^3 + 7x^4 - 14x^6 + 8x^8) / ((1-x)(1+x)(1-2x)(1+2x)(1-2x^2))`.

The question is whether these formulas hold. An answer is a proof that the generating function gives
`a(n)` for all `n ≥ 0`, or an `n` for which it fails.

The theorem below says that formula 2 is correct for every `n`, and that formula 1 holds for every
`n > 6` except `n = 8`, where it fails: `a(8) = 31`, while `7 * 15 - 14 * 7 + 8 * 2 = 23`.

The former edition stated the conjunction of formula 1 for all `n > 6` and formula 2. That conjunction is
false because of the single value `n = 8`, so it was refuted by a finite computation, and the real
question, whether the generating function is correct for all `n`, stayed unanswered.

Why it is true (the accompanying proof). At stage `2m` every cell with `|x| + |y| > m` is 0, and at stage
`2m + 1` every such cell is 1. The pattern is symmetric in the x-axis. From these facts and a direct
check of stages 0 to 3, the cells `(x, 0)` with `|x| ≤ m` are all 1 at stage `2m` for `m ≥ 2`, and all 0
at stage `2m + 1` for `m ≥ 0`. So `a(2m) = 2^(m+1) - 1` for `m ≥ 2`, `a(2m+1) = 4^(m+1) - 2^(m+1)` for
`m ≥ 0`, `a(0) = 1` and `a(2) = 2`. The formula for even `n` would give `a(2) = 3`. This one exception is
the reason why the numerator has degree 8 and why formula 1 fails at `n = 8`.

Conventions.
* A state of the grid is a function `ℤ → ℤ → Bool`, where `true` is ON (1). Rule 213 is outer totalistic:
  a cell in state `c` whose four edge neighbours have `s` ones in total gets as its next state the binary
  digit of 213 of weight `2^(2s + c)`, which is `Nat.testBit 213 (2 * s + c)`. So the next state is 1
  exactly when `c = 0` and `s ≤ 3`, or `c = 1` and `s = 3`. All cells of the infinite grid are updated at
  the same time and no finite window is used: far from the origin the grid alternates between all 0 and
  all 1.
* Stage 0 has a single 1 at the origin, and stage `n` is the result of `n` updates.
* In `a(n)` the cell `(-j, 0)` has weight `2^j` for `j = 0, ..., n`. So the leftmost cell `(-n, 0)` is the
  most significant binary digit and the origin is the units digit. Leading zeros do not change the number.
* The generating function is stated as an identity of formal power series over `ℤ` without division: the
  series of `a` times the denominator equals the numerator. The denominator has constant term 1, so this
  is the same as the quotient formula.
-/

namespace OMA.S_oeis_a279879_c2

open PowerSeries

/-- Rule 213: the next state of a cell in state `c` whose four edge neighbours have `s` ones in total is
the binary digit of 213 of weight `2^(2s + c)`. -/
def next (c : Bool) (s : ℕ) : Bool := Nat.testBit 213 (2 * s + c.toNat)

/-- One update of the whole grid `ℤ × ℤ`: every cell gets its next state from its own state and the
number of ones among its four edge neighbours. -/
def step (g : ℤ → ℤ → Bool) : ℤ → ℤ → Bool := fun x y =>
  next (g x y) ((g (x - 1) y).toNat + (g (x + 1) y).toNat + (g x (y - 1)).toNat + (g x (y + 1)).toNat)

/-- Stage `n`: stage 0 has a single 1 at the origin, and each stage is one update of the one before. -/
def stage : ℕ → ℤ → ℤ → Bool
  | 0 => fun x y => decide (x = 0 ∧ y = 0)
  | n + 1 => step (stage n)

/-- `a(n)`: the cells `(-n, 0), ..., (-1, 0), (0, 0)` of stage `n` read as a binary number, the cell
`(-j, 0)` being the digit of weight `2^j`. -/
def a (n : ℕ) : ℕ := ∑ j ∈ Finset.range (n + 1), (stage n (-(j : ℤ)) 0).toNat * 2 ^ j

theorem main :
    (PowerSeries.mk (fun n => (a n : ℤ)) *
        ((1 - X) * (1 + X) * (1 - 2 * X) * (1 + 2 * X) * (1 - 2 * X ^ 2)) =
      1 + 2 * X - 5 * X ^ 2 - 2 * X ^ 3 + 7 * X ^ 4 - 14 * X ^ 6 + 8 * X ^ 8) ∧
    (∀ n : ℕ, 6 < n →
      ((a n : ℤ) = 7 * (a (n - 2) : ℤ) - 14 * (a (n - 4) : ℤ) + 8 * (a (n - 6) : ℤ) ↔ n ≠ 8)) := by
  sorry

end OMA.S_oeis_a279879_c2
