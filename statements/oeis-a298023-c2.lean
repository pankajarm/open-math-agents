-- corrects: oeis-a298023
import Mathlib

/-!
# A298023. Balls about a trivalent node of the dual elongated triangular tiling, with the range of the recurrence corrected

Source: https://oeis.org/A298023 and https://oeis.org/A298022
Credit: corrected version by @pankajarm (former edition by @etaubman).

The primal tiling consists of alternating horizontal bands of squares and
triangles. A square in band j lies between an up-triangle in band j and a
down-triangle in band j-1. The two orientations alternate across each
triangle band. Index i runs along a band. The vertices of the dual are these
faces, with an edge across each shared side. Both trivalent orientations give
isomorphic rooted graphs by a half-turn. A298023 counts the vertices in the
closed ball, the partial sum of the coordination sequence A298022.

Barker's conjectures as printed in the entry (Colin Barker, Jan 22 2018):
  G.f.: (1 + 2*x + 4*x^2 + 4*x^3 + 3*x^4 + 2*x^5 - 2*x^8) / ((1 - x)^3*(1 + x + x^2)).
  a(n) = 2*a(n-1) - a(n-2) + a(n-3) - 2*a(n-4) + a(n-5) for n>5.

What changed. The former edition stated the recurrence as printed, for n > 5. In that range it
is false: at n = 8 the right-hand side is 163, while a(8) = 161. The printed range is a
slip: the numerator of Barker's g.f. has degree 8 and its denominator degree 5, so the g.f. gives
the recurrence exactly for n > 8; n = 8 is the only failure in the printed range (it holds at
n = 6 and n = 7). This edition states the recurrence for n > 8. The g.f. and all definitions are
unchanged. The site's review entry for the former edition says that the g.f. of the coordination
sequence A298022 was proved on the site earlier (trureturing, 2026-11-08) and that this g.f.
follows from it on division by 1 - x.
-/

namespace OMA.S_oeis_a298023_c2

inductive Face where
  | square (j i : ℤ)
  | up (j i : ℤ)
  | down (j i : ℤ)
  deriving DecidableEq

open Face

def neighbors : Face → Finset Face
  | square j i => {square j (i-1), square j (i+1), up j i, down (j-1) i}
  | up j i => {square j i, down j i, down j (i-1)}
  | down j i => {square (j+1) i, up j i, up j (i+1)}

def ball : ℕ → Finset Face
  | 0 => {up 0 0}
  | n+1 => let s := ball n; s ∪ s.biUnion neighbors

def a (n : ℕ) : ℤ := (ball n).card

def conjecture : Prop :=
  let A : PowerSeries ℤ := PowerSeries.mk a
  let X : PowerSeries ℤ := PowerSeries.X
  A * ((1-X)^3 * (1+X+X^2)) = 1+2*X+4*X^2+4*X^3+3*X^4+2*X^5-2*X^8 ∧
  ∀ n : ℕ, 8 < n → a n = 2*a (n-1) - a (n-2) + a (n-3) - 2*a (n-4) + a (n-5)

theorem main : conjecture := by
  sorry

end OMA.S_oeis_a298023_c2
