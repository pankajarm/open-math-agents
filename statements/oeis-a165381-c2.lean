-- corrects: oeis-a165381
import Mathlib

/-!
# A165381, slanted n X 4 arrays with four connected colours: Barker's
generating function, closed formula and Hardin's recurrence, for the real
array count

Source: https://oeis.org/A165381
Credit: @pankajarm

Entry A165381 (R. H. Hardin, Sep 17 2009), offset 2: number of slanted
n X 4 (i=1..n) X (j=i..4+i-1) 1..4 arrays with all 1s connected, all 2s
connected, all 3s connected, all 4s connected, 1 in the upper left corner,
2 in the upper right corner, 3 in the lower left corner, 4 in the lower
right corner, and with no element having more than 3 neighbors with the
same value. Formula section:
Empirical: a(n) = 3*a(n-1) - 3*a(n-2) + a(n-3) for n>=9.
Conjectures from Colin Barker, Feb 26 2018:
G.f.: x^2*(37 + 174*x + 268*x^2 + 249*x^3 + 58*x^4 + 13*x^5 + x^6) / (1 - x)^3.
a(n) = 4*(817 - 540*n + 100*n^2) for n>5.

The parent statement `statements/oeis-a165381.lean` asks for these three
lines, but its a(n) is not the number of arrays: it is the output of a
hand-written transfer automaton over diagonal layers (pack, advance, run),
and nothing in it says that this automaton counts the arrays of the
entry. This edition states the same three lines for the array count
itself.

The count. An array with n rows is a map x : Fin n -> Fin 4 -> Fin 4; the
entry x i j stands for the cell in row i and column i + j of the slanted
array, and the value v stands for the colour v + 1 of the entry. Two
cells are neighbours when they are next to each other in a row, or one
below the other in a column: the cell below (i, j) is (i + 1, j - 1).
`same x p q` says that p and q are neighbours with the same value. A
value class is connected when any two cells with equal values are joined
by a chain of such steps (`Relation.ReflTransGen`). The corners of the
first row hold the values 0 and 1 (colours 1 and 2), the corners of the
last row the values 2 and 3 (colours 3 and 4), and no cell has more than
three neighbours with its own value. `a n` is the number of such arrays.
For n = 1 the corner conditions contradict each other, so a 1 = 0; for
n = 0 the empty array is counted by `a` and is left out of the series,
which starts at x^2 as in the entry.

Earlier work. The sequence and the empirical recurrence are due to
R. H. Hardin (2009), the generating function and the closed formula were
conjectured by Colin Barker (2018). The parent statement was submitted by
@VestigeClub (upstream PR 41289, merged 2026-11-28). The parent's three
lines, for the parent's automaton, were proved in Lean by @marcusbuffett
(upstream PR 45318, opened 2026-11-28, merged 2026-11-29, a 75-state
transfer certificate checked by the kernel) and by @VestigeClub in the
open upstream PR 45649 (2026-11-28); this edition does not claim those.
Upstream review issue 200487 (CydeWeys) records that the parent defines
a(n) through an unverified automaton instead of the arrays. For the sibling entry A165373 (the same arrays without the
neighbour rule) a comment by Cameron-Lyons on upstream issue 200485
(2026-12-15) describes an automaton argument over diagonal layers in
prose and reports a Lean proof for all n >= 2, with no file linked. Outside
upstream, github.com/Saliodev/solved-conjectures (commit 73b1a6c9, 2026-12-15,
solves/oeis-a165381/lean/Main.lean) already proves in Lean the closed
formula (n >= 6) and Hardin's recurrence (n >= 9) for the array count
(`A165381_formula_nat`, `A165381_rec_nat`); that file was not compiled
here, and those lines are not claimed as new. The proof given with this edition
is a Lean formalisation of the transfer argument that underlies Hardin's
and Barker's lines: the cells are added one at a time in reading order,
the state is the last three cells with their connections, and the
automaton's 183 states at row ends are listed and checked in the proof
file. It is a formalisation of that standard method, with the result
conjectured by the people named above.
-/

namespace OMA.S_oeis_a165381_c2

open PowerSeries Finset

/-- Cells are neighbours: next to each other in a row, or one below the other in a column
(the cell below `(i, j)` is `(i + 1, j - 1)`). -/
def adj {n : ℕ} (p q : Fin n × Fin 4) : Prop :=
  (p.1 = q.1 ∧ ((p.2 : ℕ) + 1 = q.2 ∨ (q.2 : ℕ) + 1 = p.2)) ∨
    ((p.1 : ℕ) + 1 = q.1 ∧ (q.2 : ℕ) + 1 = p.2) ∨
    ((q.1 : ℕ) + 1 = p.1 ∧ (p.2 : ℕ) + 1 = q.2)

/-- Neighbours with the same value. -/
def same {n : ℕ} (x : Fin n → Fin 4 → Fin 4) (p q : Fin n × Fin 4) : Prop :=
  adj p q ∧ x p.1 p.2 = x q.1 q.2

/-- Every value class is connected. -/
def connected {n : ℕ} (x : Fin n → Fin 4 → Fin 4) : Prop :=
  ∀ p q : Fin n × Fin 4, x p.1 p.2 = x q.1 q.2 → Relation.ReflTransGen (same x) p q

/-- The corners: values 0 and 1 at the ends of the first row, 2 and 3 at the ends of the last. -/
def corners {n : ℕ} (x : Fin n → Fin 4 → Fin 4) : Prop :=
  ∀ i : Fin n, ((i : ℕ) = 0 → x i 0 = 0 ∧ x i 3 = 1) ∧ ((i : ℕ) + 1 = n → x i 0 = 2 ∧ x i 3 = 3)

open Classical in
/-- No cell has more than three neighbours with its own value. -/
def fewEqual {n : ℕ} (x : Fin n → Fin 4 → Fin 4) : Prop :=
  ∀ p : Fin n × Fin 4, ((univ : Finset (Fin n × Fin 4)).filter fun q => same x p q).card ≤ 3

open Classical in
/-- A165381: the number of slanted arrays with `n` rows that satisfy the conditions. -/
noncomputable def a (n : ℕ) : ℕ :=
  ((univ : Finset (Fin n → Fin 4 → Fin 4)).filter fun x =>
    corners x ∧ connected x ∧ fewEqual x).card

/-- Barker's generating function, Barker's closed formula for n > 5 and Hardin's recurrence
for n >= 9, for the number of arrays. -/
theorem main :
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) * (1 - X) ^ 3 =
      X ^ 2 * (37 + 174 * X + 268 * X ^ 2 + 249 * X ^ 3 + 58 * X ^ 4 + 13 * X ^ 5 + X ^ 6) ∧
    (∀ n : ℕ, 5 < n → (a n : ℚ) = 4 * (817 - 540 * (n : ℚ) + 100 * (n : ℚ) ^ 2)) ∧
    (∀ n : ℕ, 9 ≤ n → (a n : ℚ) = 3 * a (n - 1) - 3 * a (n - 2) + a (n - 3)) := by
  sorry

end OMA.S_oeis_a165381_c2
