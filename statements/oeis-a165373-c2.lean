-- corrects: oeis-a165373
import Mathlib

/-!
# A165373, slanted n X 4 arrays with four connected colours: Barker's
generating function, closed formula and Hardin's recurrence, for the real
array count

Source: https://oeis.org/A165373
Credit: @pankajarm

Entry A165373 (R. H. Hardin, Sep 17 2009), offset 2: number of slanted
n X 4 (i=1..n) X (j=i..4+i-1) 1..4 arrays with all 1s connected, all 2s
connected, all 3s connected, all 4s connected, 1 in the upper left corner,
2 in the upper right corner, 3 in the lower left corner, and 4 in the
lower right corner. Formula section:
Empirical: a(n) = 5*a(n-1) - 10*a(n-2) + 10*a(n-3) - 5*a(n-4) + a(n-5) for n>=8.
Conjectures from Colin Barker, Mar 25 2018:
G.f.: x^2*(37 + 120*x + 254*x^2 + 204*x^3 - 171*x^4 + 68*x^5) / (1 - x)^5.
a(n) = (1107 - 1060*n + 716*n^2 - 320*n^3 + 64*n^4) / 3 for n>2.

The parent statement `statements/oeis-a165373.lean` asks for these three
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
last row the values 2 and 3 (colours 3 and 4). `a n` is the number of
such arrays. For n = 1 the corner conditions contradict each other, so
a 1 = 0; for n = 0 the empty array is counted by `a` and is left out of
the series, which starts at x^2 as in the entry.

Earlier work. The sequence and the empirical recurrence are due to
R. H. Hardin (2009), the generating function and the closed formula were
conjectured by Colin Barker (2018). The parent statement was submitted by
@VestigeClub (upstream PR 41229, merged 2026-11-28). The parent's lines,
for the parent's automaton, were proved in Lean by @marcusbuffett
(upstream PR 45281, opened 2026-11-28, merged 2026-11-29) and by
@VestigeClub in the open upstream PR 45593 (2026-11-28); this edition
does not claim those. Upstream review issue 200485 (CydeWeys) records that the
parent defines a(n) through an unverified automaton instead of the
arrays. In a comment on that issue (2026-12-15) Cameron-Lyons gives the
automaton argument in prose (diagonal layers, three connectivity tests)
and reports that it was proved in Lean for all n >= 2; no Lean file is
linked there, and none was found in that author's pull requests or fork
on 2026-12-29. The argument that the array count is a transfer count is
theirs and Hardin's and Barker's before them; what this edition adds is
only a checked Lean formalisation for the array count, by a different
automaton: the cells are added one at a time in reading order, the state
is the last three cells with their connections, and the automaton's 84
states at row ends are listed and checked in the proof file. It is not a
first proof of the result.
-/

namespace OMA.S_oeis_a165373_c2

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
/-- A165373: the number of slanted arrays with `n` rows that satisfy the conditions. -/
noncomputable def a (n : ℕ) : ℕ :=
  ((univ : Finset (Fin n → Fin 4 → Fin 4)).filter fun x => corners x ∧ connected x).card

/-- Barker's generating function, Barker's closed formula for n > 2 and Hardin's recurrence
for n >= 8, for the number of arrays. -/
theorem main :
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) * (1 - X) ^ 5 =
      X ^ 2 * (37 + 120 * X + 254 * X ^ 2 + 204 * X ^ 3 - 171 * X ^ 4 + 68 * X ^ 5) ∧
    (∀ n : ℕ, 2 < n → (a n : ℚ) =
      (1107 - 1060 * (n : ℚ) + 716 * (n : ℚ) ^ 2 - 320 * (n : ℚ) ^ 3 + 64 * (n : ℚ) ^ 4) / 3) ∧
    (∀ n : ℕ, 8 ≤ n → (a n : ℚ) =
      5 * a (n - 1) - 10 * a (n - 2) + 10 * a (n - 3) - 5 * a (n - 4) + a (n - 5)) := by
  sorry

end OMA.S_oeis_a165373_c2
