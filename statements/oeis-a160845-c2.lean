-- corrects: oeis-a160845
import Mathlib

/-!
# A160845, distinct straight lines through a five-row grid: Barker's
recurrence with its true range

The parent statement asks for Barker's recurrence
a(n) = a(n-1) + a(n-3) - a(n-5) - a(n-7) + a(n-8) for every n > 7, as the
entry prints it, together with the generating function. The printed range is
a slip: the recurrence fails at n = 9 (a(9) = 454, the right side is 449),
and the generating function of the entry, whose numerator has the term
5 x^9, already encodes that exception. This edition states what is true:

* the generating function identity, cleared of its denominator, for every n;
* the recurrence at n = 8 and at every n ≥ 10;
* the failure of the recurrence at n = 9.

The definitions are those of the parent, unchanged: a(n) is the number of
distinct straight lines through at least two points of the grid with n
columns and 5 rows, a line being recorded by its primitive direction and its
intercept. Nothing about the sequence is assumed; the count is derived from
the definition for every n.

Earlier work. The sequence and a formula for it are due to Seppo Mustonen
(entry A160845, 2009, and the paper On lines and their intersection points
in a rectangular grid of points). The recurrence and the generating function
are conjectures of Colin Barker (2015) in the entry. The parent statement
`statements/oeis-a160845.lean` was formalized by @KoaOkano, and
`proofs/oeis-a160845.lean` by @caa1982 (pull request 26474) disproves it by
evaluating the recurrence at n = 9. The site's review of that disproof notes
that it exploits the off-by-one in the printed range and that the recurrence
holds for n ≥ 10 as far as checked (to 29).

The range slip was found by @chalu72 (upstream issue 147802, 2026-11-30),
who checked on the 45 listed terms that the recurrence fails only at n = 9
and that the generating function agrees with the data. @ckpxgfnksd-max
(upstream issue 227055, 2026-12-08, Geometric grid-line counts and minimal
denominators) published a written mathematical proof, from the geometric
count, of the generating function and of the recurrence for every n ≥ 10
with the discrepancy 5 at n = 9, by Mustonen's primitive-direction formula,
Moebius inversion and the reduced denominator for every grid width. That
issue has no Lean; the result stated here is theirs, and only the Lean
formalization and its proof are claimed by this edition.

Source: https://oeis.org/A160845
Credit: @pankajarm
-/

namespace OMA.S_oeis_a160845_c2

abbrev Point := ℕ × ℕ
abbrev Line := ℤ × ℤ × ℤ

def grid (n : ℕ) : Finset Point := (Finset.range n).product (Finset.range 5)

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

def lag (d n : ℕ) : ℤ := if d ≤ n then sequence (n-d) else 0
def numerator (n : ℕ) : ℤ := if n = 1 then 1 else if n = 2 then 26 else if n = 3 then 25 else if n = 4 then 40 else if n = 5 then 20 else if n = 6 then 16 else if n = 7 then 1 else if n = 9 then 5 else 0

theorem main :
    (∀ n : ℕ, lag 0 n - lag 1 n - lag 3 n + lag 5 n + lag 7 n - lag 8 n = numerator n) ∧
    (∀ k : ℕ, k ≠ 1 → sequence (k+8) = sequence (k+7) + sequence (k+5) - sequence (k+3) - sequence (k+1) + sequence (k+0)) ∧
    sequence 9 ≠ sequence 8 + sequence 6 - sequence 4 - sequence 2 + sequence 1 := by
  sorry

end OMA.S_oeis_a160845_c2
