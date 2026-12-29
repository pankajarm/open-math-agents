-- corrects: oeis-a293452
import Mathlib

/-!
# The one-row toroidal sandpile (corrected edition)

Sources: https://oeis.org/A293452, https://oeis.org/A249872, https://oeis.org/A023855.
Credit: corrected version by @pankajarm (former edition by @shunyaekam).

The entry. A293452: Triangle T(n,k) read by rows: T(n,k) is the number of iterations to reach a
final state for an n X k lattice of sandpiles on a torus according to rules specified in A249872.
Offset 1, data 0, 1, 7, 2, 14, 28, 7, 35, 65, 133, 10, 47, 86, 198, 316, 22, ... Formula line:
  Conjecture: T(n,1) = A023855(n).
A023855 (offset 1): 1, 2, 7, 10, 22, 28, 50, ..., a(n) = Sum_{k=1..floor((n+1)/2)} k*(n-k+1).

What changed. The first entries of the rows are T(n,1) = 0, 1, 2, 7, 10, 22 for n = 1..6, while
A023855(n) = 1, 2, 7, 10, 22 for n = 1..5. So the printed formula is off by one in the index:
the data satisfy T(n,1) = A023855(n-1), with the empty sum 0 for n = 1. The former edition stated
the printed formula; this edition states T(n,1) = A023855(n-1) for every n >= 1. Only the index
in the last line of the theorem changes; the model of the sandpile is that of the former edition,
word for word.

Earlier work. The file that refuted the former edition on the site is reported, in the site's
review, to contain also a proof of the shifted formula. The proof given with this edition was
written without that file and is independent of it.

Site zero is a sink. On a strip of width one, the two vertical neighbors
of each nonsink site are that site itself, so a legal toppling costs it
two grains net. Both horizontal edges are retained, even when their
endpoints coincide.
-/

namespace OMA.S_oeis_a293452_c2

abbrev Heights (n : ℕ) := Fin n → ℕ

def initial (n : ℕ) : Heights n :=
  fun j => if j.val = 0 then 0 else 4

def topple {n : ℕ} (c : Heights n) (i : Fin n) : Heights n :=
  fun j => if j.val = 0 then 0 else
    (if j = i then c j - 2 else c j) +
    (if j.val = (i.val + 1) % n then 1 else 0) +
    (if j.val = (i.val + n - 1) % n then 1 else 0)

/-- The list records every toppling, in order, up to stabilization. -/
def completes {n : ℕ} : Heights n → List (Fin n) → Prop
  | c, [] => ∀ j, c j < 4
  | c, i :: rest => i.val ≠ 0 ∧ 4 ≤ c i ∧ completes (topple c i) rest

/-- A023855 in the OEIS offset-one convention. -/
def rectangleSum (n : ℕ) : ℕ :=
  ∑ j ∈ Finset.range ((n + 1) / 2), (j + 1) * (n - j)

/-- The formula of A293452 with the index shift corrected, quantified over
positive row indices. The equivalence specifies existence of a completed run
of the stated length and excludes all other lengths. -/
theorem main : ∀ n : ℕ, 1 ≤ n → ∀ m : ℕ,
    (∃ moves : List (Fin n), completes (initial n) moves ∧ moves.length = m) ↔
      m = rectangleSum (n - 1) := by
  sorry

end OMA.S_oeis_a293452_c2
