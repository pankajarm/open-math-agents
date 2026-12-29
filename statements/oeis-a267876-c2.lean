-- corrects: oeis-a267876
import Mathlib

/-!
# OEIS A267876: Barker's conjectures for the binary representation of Rule 233, with the range of the recurrence corrected

Source: https://oeis.org/A267876 (Colin Barker, Jan 22 2016 and Apr 20 2019)
Credit: corrected version by @pankajarm.

Entry A267876 (Robert Price, Jan 21 2016), offset 0: Binary representation of the n-th iteration of the Rule 233 elementary cellular automaton starting with a single ON (black) cell.
Formula section:
Conjectures from Colin Barker, Jan 22 2016 and Apr 20 2019: (Start)
a(n) = 101*a(n-1)-100*a(n-2) for n>3.
G.f.: (1-101*x+10201*x^2+89910*x^3-100000*x^5) / ((1-x)*(1-100*x)).
(End)

Formalization notes:
* Rule numbering: Wolfram's numbering of elementary cellular automata; the new value of cell i is
  bit 4l + 2c + r of the rule number, where l, c, r are the old values of cells i-1, i, i+1.
* Initial condition: at stage 0 cell 0 is ON and every other cell of Z is OFF; each stage applies
  the rule to every cell (Rule 233 maps 000 to ON and 111 to ON), as
  CellularAutomaton[rule, {{1},0}, ...] does in the entry's program.
* Counting convention: a(n) writes the cells -n..n of stage n as binary digits, leftmost cell
  first, and reads them in base 10, as the entry's program does (Take the middle 2n+1 cells,
  FromDigits with the default base 10).
* The statement is the conjunction of Barker's recurrence and generating function. The recurrence is stated in the
  integers, for n > 5 instead of the printed n > 3 (see What changed). Since the denominator of the generating function
  has constant term 1, the identity A(x) = N/D for A(x) = Sum_(n >= 0) a(n) x^n is stated as
  A * D = N in the formal power series ring over the integers.
* Controls from the entry: the definition gives 1, 0, 10101, 1110111, 111111111, 11111111111 for n = 0..5.

What changed. The former edition stated the recurrence with the printed range, n > 3. In that
range it is false: at n = 5 the right-hand side is 11111211111, while a(5) = 11111111111, and the
former edition was refuted there (the recurrence does hold at n = 4). The printed range is a slip:
the numerator of Barker's g.f. has degree 5 and its denominator degree 2, so the g.f. gives the
recurrence exactly for n > 5. This edition states the recurrence for n > 5. The g.f. and all
definitions are unchanged.
-/

namespace OMA.S_oeis_a267876_c2

open PowerSeries

/-- Wolfram's code: the new cell is bit 4l + 2c + r of the rule number. -/
def eca (rule : ℕ) (l c r : Bool) : Bool := Nat.testBit rule (4 * l.toNat + 2 * c.toNat + r.toNat)

/-- Stage t of Rule 233 from a single ON cell at 0. -/
def state : ℕ → ℤ → Bool
  | 0, i => decide (i = 0)
  | t + 1, i => eca 233 (state t (i - 1)) (state t i) (state t (i + 1))

/-- A267876(n): the cells -n..n of stage n read as base-10 digits, leftmost first. -/
def a (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (2 * n + 1), if state n ((k : ℤ) - (n : ℤ)) then 10 ^ (2 * n - k) else 0

/-- Barker's recurrence and generating function. -/
theorem main :
    (∀ n : ℕ, 5 < n →
      (a n : ℤ) = 101 * a (n - 1) - 100 * a (n - 2)) ∧
    mk (fun n => (a n : ℤ)) * ((1 - X) * (1 - 100 * X)) =
      (1 - 101 * X + 10201 * X ^ 2 + 89910 * X ^ 3 - 100000 * X ^ 5 : PowerSeries ℤ) := by
  sorry

end OMA.S_oeis_a267876_c2
