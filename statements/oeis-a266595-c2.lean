-- corrects: oeis-a266595
import Mathlib

/-!
# A266595: the number of OFF cells in the rows of Rule 37

Source: https://oeis.org/A266595
Credit: @pankajarm

A266595(n) is the number of OFF (white) cells in the n-th iteration of the elementary cellular
automaton Rule 37 started from a single ON (black) cell. The data begin
0, 2, 2, 5, 6, 5, 10, 5, 14, 5. The entry records three conjectures of Colin Barker
(Jan 02 2016 and Apr 18 2019):

  a(n) = (2*(-1)^n*n + 2*n - 7*(-1)^n + 3)/2 for n > 1,
  a(n) = 2*a(n-2) - a(n-4) for n > 4,
  G.f.: x*(2 + 2*x + x^2 + 2*x^3 - 3*x^4) / ((1-x)^2*(1+x)^2).

The problem asks for a proof that the closed form holds for all n >= 2, that is, a(n) = 2n - 2 for
even n >= 2 and a(n) = 5 for odd n >= 3. It lists the recurrence and the generating function as
equivalent forms, and it gives the recurrence the range n > 5, because the range n > 4 printed in
the entry is wrong: a(5) = 5, but 2 a(3) - a(1) = 2*5 - 2 = 8.

The theorem below has four parts:
1. the closed form for every n >= 2,
2. the recurrence for every n > 5,
3. the recurrence is false at n = 5, so the range n > 4 of the entry cannot be kept,
4. the generating function.

The former edition stated the recurrence for all n > 4, as printed in the entry:
`∀ n : ℕ, 4 < n → (a n : ℤ) = 2 * a (n - 2) - a (n - 4)`. Its instance n = 5 is false, so the
former statement, a conjunction of the three formulas, was false as a whole and could only be
disproved. A disproof of that conjunction says nothing about the closed form, which is what the
problem asks to prove. Here the recurrence has the range n > 5 of the problem text.

Conventions.
* Rule 37 in Wolfram's numbering: the new value of a cell is ON exactly when its neighbourhood
  (left, self, right) is 101, 010 or 000, since 37 = 32 + 4 + 1 has the bits 5, 2 and 0.
* At time 0 only cell 0 is ON. The line is infinite and every cell is updated in every step. Since
  000 gives ON and 111 gives OFF, the cells far away are ON at odd times and OFF at even times.
* Row n consists of the 2n + 1 cells -n, ..., n, and a(n) counts the OFF cells among them.
* The closed form is an equation of rational numbers; its right side is always an integer.
* The recurrence is an equation of integers. For n > 5 the indices n - 2 and n - 4 are at least 2.
* The generating function is A(x) = Sum_{n >= 0} a(n) x^n as a formal power series with integer
  coefficients; a(0) = 0, so the sum from n = 1 is the same. The denominator has constant term 1,
  so A(x) = N(x) / D(x) is stated as A(x) * D(x) = N(x).
-/

namespace OMA.S_oeis_a266595_c2

open PowerSeries

/-- Wolfram's numbering of elementary cellular automata: the new value of a cell whose left
neighbour, own value and right neighbour are `l`, `c`, `r` is bit `4l + 2c + r` of the rule
number. -/
def eca (rule : ℕ) (l c r : Bool) : Bool := Nat.testBit rule (4 * l.toNat + 2 * c.toNat + r.toNat)

/-- `state t i` is the value (`true` is ON) of cell `i` at time `t` for Rule 37, started at time 0
from the single ON cell 0 on the infinite line. -/
def state : ℕ → ℤ → Bool
  | 0, i => decide (i = 0)
  | t + 1, i => eca 37 (state t (i - 1)) (state t i) (state t (i + 1))

/-- A266595(n): the number of OFF cells among the `2n + 1` cells `-n, ..., n` at time `n`. These
are the cells `j - n` for `j = 0, ..., 2n`. -/
def a (n : ℕ) : ℕ :=
  ((Finset.range (2 * n + 1)).filter fun j : ℕ => state n ((j : ℤ) - (n : ℤ)) = false).card

theorem main :
    (∀ n : ℕ, 2 ≤ n → (a n : ℚ) = (2 * (-1) ^ n * n + 2 * n - 7 * (-1) ^ n + 3) / 2) ∧
    (∀ n : ℕ, 5 < n → (a n : ℤ) = 2 * a (n - 2) - a (n - 4)) ∧
    (a 5 : ℤ) ≠ 2 * a 3 - a 1 ∧
    mk (fun n => (a n : ℤ)) * ((1 - X) ^ 2 * (1 + X) ^ 2) =
      (X * (2 + 2 * X + X ^ 2 + 2 * X ^ 3 - 3 * X ^ 4) : PowerSeries ℤ) := by
  sorry

end OMA.S_oeis_a266595_c2
