-- corrects: oeis-a160848
import Mathlib

/-!
# A160848, distinct straight lines through an eight-row grid: Barker's
generating function and recurrence for the real count

The entry counts the straight lines through at least two points of an
8 X n grid of points, and Barker conjectures a rational generating function
and a linear recurrence of order 20 for n > 21. The parent statement does not
define that count: its a(n) is produced by a second-difference recursion
copied from the entry's Mathematica program, so the conjectures become
algebra on a formula and the geometric content is carried by nothing in the
statement. That is why the site flagged it.

This edition defines a(n) as the number of distinct lines themselves: all
pairs of different points of the grid with n columns and 8 rows, each pair
recorded by its primitive direction (u, v) and the intercept u*y - v*x, with
repeated descriptions counted once. For that count it states Barker's
generating function identity and his recurrence for every n > 21, exactly
as printed in the entry. The count is derived from the definition for
every n; no formula for it is assumed.

Earlier work. The sequence and a formula for it are due to Seppo Mustonen
(entry A160848, 2009, and the paper On lines and their intersection points
in a rectangular grid of points); the entry's Mathematica program computes
the terms from second differences. The generating function and the
recurrence are conjectures of Colin Barker (2017) in the entry. The parent
statement `statements/oeis-a160848.lean` is credited to @physbuzz, and
`proofs/oeis-a160848.lean` by @Aijy0264561 (pull request 39054) proves the
conjectures for the sequence defined by the program's second-difference
recursion. The definition of a line by primitive direction and intercept
is the one used in `statements/oeis-a160845.lean` (@KoaOkano) for the
five-row grid.

@ckpxgfnksd-max (upstream issue 227055, 2026-12-08, Geometric grid-line
counts and minimal denominators) published a written mathematical proof,
from the geometric count, of Barker's generating functions and recurrences
for A160848, A160849 and A160850, by Mustonen's primitive-direction formula,
Moebius inversion and the reduced denominator for every grid width, with the
recurrence starting at n = 22. That issue has no Lean; the result stated
here is theirs, and only the Lean formalization and its proof are claimed
by this edition.

In Lean, github.com/Foundation-0/math0 (commit e4162525, 2026-10-24,
lean/Math0/Frontier/OEIS/A160848.lean, `Math0.Frontier.A160848.result`)
already proves the recurrence for n > 21 from its own geometric count of
point sets; that file was not compiled here, and the recurrence is not
claimed as new.

Source: https://oeis.org/A160848
Credit: @pankajarm
-/

namespace OMA.S_oeis_a160848_c2
open PowerSeries

abbrev Point := ℕ × ℕ
abbrev Line := ℤ × ℤ × ℤ

def grid (n : ℕ) : Finset Point := (Finset.range n).product (Finset.range 8)

def line (p q : Point) : Line :=
  let dx := (q.1 : ℤ) - p.1
  let dy := (q.2 : ℤ) - p.2
  let g : ℤ := Nat.gcd dx.natAbs dy.natAbs
  let u := dx / g
  let v := dy / g
  (u,v,u*(p.2 : ℤ)-v*(p.1 : ℤ))

def lines (n : ℕ) : Finset Line :=
  (((grid n).product (grid n)).filter fun pq =>
    pq.1.1 < pq.2.1 ∨ (pq.1.1 = pq.2.1 ∧ pq.1.2 < pq.2.2)).image fun pq => line pq.1 pq.2

def sequence (n : ℕ) : ℤ := ((lines n).card : ℤ)

theorem main :
    mk sequence * ((1-X)^3*(1+X)*(1-X+X^2)*(1+X^2)*(1+X+X^2)*(1+X+X^2+X^3+X^4)*(1+X+X^2+X^3+X^4+X^5+X^6)) = X*(1 + 66*X + 132*X^2 + 304*X^3 + 492*X^4 + 771*X^5 + 1003*X^6 + 1273*X^7 + 1390*X^8 + 1480*X^9 + 1374*X^10 + 1241*X^11 + 971*X^12 + 739*X^13 + 476*X^14 + 296*X^15 + 140*X^16 + 74*X^17 + 17*X^18 + 8*X^19 + 8*X^20) ∧
    ∀ n : ℕ, 21 < n → sequence n = - sequence (n-2) + sequence (n-5) + sequence (n-6) + 2*sequence (n-7) + sequence (n-8) + sequence (n-9) - sequence (n-11) - sequence (n-12) - 2*sequence (n-13) - sequence (n-14) - sequence (n-15) + sequence (n-18) + sequence (n-20) := by
  sorry

end OMA.S_oeis_a160848_c2
