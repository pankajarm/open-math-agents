-- corrects: oeis-a326397
import Mathlib

/-!
# A326397: kept neighbour pairs at a second seating, reflections counted once (corrected edition)

Source: https://oeis.org/A326397
Credit: corrected version by @pankajarm (former edition by @KoaOkano).

The entry (Witold Tatkiewicz, Aug 01 2019; offset 0), as it stands today:
  Triangle T(n,k) read by rows: T(n,k) = number of ways of seating n people around a table for
  the second time so that k pairs are maintained. Reflected sequences are counted as one.
Its comment and formula lines used here:
  Weighted average of each row using k as weights converges to 2 for large n and is given by
  the following formula: (Sum_{k} T(n,k)*k)/(Sum_{k} T(n,k)) = 2/(n-1) + 2 (conjectured).
  T(n,n-3) = 1/2*n^3 + 3/4*n^2 - 2 (conjectured);
  T(n,n-3) = (2/3)*n^4 + 3*n^3 + (1/3)*n^2 - 7*n + 3 for n > 4 (conjectured);
Rows 3 to 7 of the entry: 0 0 0 3 / 0 0 8 0 4 / 5 0 25 25 0 5 / 18 72 90 120 54 0 6 /
161 490 784 637 343 98 0 7. The entry's example says that rotations of a seating are
different seatings and that a seating and its mirror image are one.

What changed. The former edition stated both printed formulas for T(n,n-3) with the variable
n. They contradict each other and the data: T(5,2) = 25, while the quartic at n = 5 is 768.
As the site's problem text says, the variable of the quartic is the number m = n - 3 of kept
pairs: 25, 120, 343, 768 are its values at m = 2, 3, 4, 5. This edition states
* the mean of row n is 2 + 2/(n-1) for every n ≥ 3, and tends to 2;
* T(n,n-3) = (2/3)m^4 + 3m^3 + (1/3)m^2 - 7m + 3 with m = n - 3, for every n > 4.
The cubic line is left out: it is not an integer for odd n, matches no diagonal, and the
site's problem text says it is not part of the question. No value was replaced by one of
ours; the entry itself has not been changed.

Not stated here: the entry's lines T(n,n) = n, T(n,n-1) = 0 and its conjectured lines for
T(n,n-4), T(n,n-5), T(n,n-6) (the last one is printed with the coefficient 10647/0); they
are not in the site's question.

Earlier work. For n ≥ 3, T(n,k) is n times the entry of A326411 (rotations also counted
once), so formula 2 is n times T(n,n-3) = n(n-4)(2n-7)/3 of A326411, which that entry
attributes to P. Poulet, Query 4750, L'Intermediaire des Mathematiciens 26 (1919), 117-121,
as corrected by N. J. A. Sloane on Mar 09 2022. We do not know of a published proof of the
mean formula; it is the elementary fact that each of the n old pairs is kept with
probability 2/(n-1). For A326411 itself, issue 113490 of lefttosolve2/open-math-agents
(@matthewalbert-tech, 2026-11-29) identified the same slip of variable, and issue 367971
(@chalu72, 2026-12-25) links a complete Lean proof of its three diagonal formulas by an
insertion recurrence with seven kinds of gap; a comment there mentions a note by
@taylorbereiter with an inclusion-exclusion proof, which we did not read. The Lean proof of
this edition uses an insertion recurrence of the same kind, and chalu72's was public first.
On 2026-12-29 we found no issue, pull request or Lean proof about A326397 itself. What is
ours is the Lean proof of the two statements about A326397.

Reading of the source. The people are 0, ..., n-1 and at the first seating person i sits on
seat i. A second seating is a list of the people in seat order; two people form a kept pair
when they are neighbours both times, seats being arranged in a circle. Every order is a
seating, so rotations are different; a seating and its reversal are counted once (the former
edition used permutations of Fin n with the same meaning). Rows 0, 1, 2 of the entry are
conventions and are not used. The mean formula is stated for n ≥ 3; at n = 2 the row is
0 0 1 with mean 2, not 4.
-/

namespace OMA.S_oeis_a326397_c2
open Filter Topology

/-- At the first seating person `i` sits on seat `i` of the round table, so `a` and `b` are
neighbours the first time exactly when they differ by one modulo `n`. -/
def oldPair (n a b : ℕ) : Bool :=
  decide ((a + 1) % n = b ∨ (b + 1) % n = a)

/-- A second seating is the list `q` of the people in the order of the seats. `kept n q` is the
number of seats whose occupant and the occupant of the next seat (the last seat is next to
the first) were neighbours the first time. -/
def kept (n : ℕ) (q : List ℕ) : ℕ :=
  (q.zip (q.rotate 1)).countP (fun ab => oldPair n ab.1 ab.2)

/-- `T(n,k)`: the number of second seatings of the people `0, ..., n-1` with exactly `k` kept
pairs. All `n!` orders are seatings (rotations count as different); a seating and its
reversal are counted once, by keeping the one whose first person is smaller than its last. -/
def entry (n k : ℕ) : ℕ :=
  ((List.range n).permutations'.filter fun q =>
    decide (q.headD 0 < q.getLastD 0) && decide (kept n q = k)).length

/-- The mean number of kept pairs in row `n`. -/
noncomputable def mean (n : ℕ) : ℝ :=
  (∑ k ∈ Finset.range (n + 1), (k : ℝ) * entry n k) /
    (∑ k ∈ Finset.range (n + 1), (entry n k : ℝ))

theorem main :
    ((∀ n : ℕ, 3 ≤ n → mean n = 2 + 2 / ((n : ℝ) - 1)) ∧ Tendsto mean atTop (𝓝 2)) ∧
    (∀ n : ℕ, 4 < n → (entry n (n - 3) : ℚ) =
      2 / 3 * ((n : ℚ) - 3) ^ 4 + 3 * ((n : ℚ) - 3) ^ 3 + 1 / 3 * ((n : ℚ) - 3) ^ 2 -
        7 * ((n : ℚ) - 3) + 3) := by
  sorry

end OMA.S_oeis_a326397_c2
