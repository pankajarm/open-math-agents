-- corrects: oeis-a288925
import Mathlib

/-!
# A288925: iterate lengths of the mapping 00->1000, 10->0001 and the recurrence a(n) = a(n-1) + a(n-2) + 3*a(n-4) - 2*a(n-5), with the fourth initial value corrected to 14

Source: https://oeis.org/A288925
Credit: corrected version by @pankajarm (former edition by @agchua).

Comment of A288925 (the entry is by Clark Kimberling, Jun 25 2017):
  Conjecture: a(n) is the number of letters (0's and 1's) in the n-th iterate of the mapping
  00->1000, 10->0001, starting with 00; see A288226.
The entry's name line reads: a(n) = a(n-1) + a(n-2) + 3*a(n-4) - 2*a(n-5) for n >= 5, where
a(0) = 2, a(1) = 4, a(2) = 8, a(3) = 13, a(4) = 26. Offset 0.
The iterates are those of A288926, the entry for this mapping, whose Mathematica program
starts with w(0) = 00 and sets w(n) = StringReplace[w(n-1), {00 -> 1000, 10 -> 0001}], and whose
list of iterates begins 00, 1000, 00011000, 10000100011000. StringReplace reads the word from the
left; at each position it replaces a block 00 or 10 that starts there and continues after the
block, and otherwise it keeps the letter and moves on by one. Words are lists of Booleans, the
letter 0 being false and the letter 1 being true.

What changed. The former edition took the initial values as printed, with a(3) = 13. The third
iterate 10000100011000 has 14 letters, so the printed claim fails at n = 3, and with 13 the
recurrence gives 47, 89, 159, ... while the iterates have 48, 90, 164, ... letters. This edition
changes the single initial value a(3) from 13 to 14 and nothing else: it states that the iterate
lengths 2, 4, 8, 14, 26, 48, 90, 164, 304, ... satisfy the entry's recurrence for all n >= 5.
The sequence `a` below therefore differs from the listed terms of A288925 from index 3 on. The
definitions of `step` and `w` are those of the former edition.
-/

namespace OMA.S_oeis_a288925_c2

/-- The recurrence of A288925, a(n) = a(n-1) + a(n-2) + 3a(n-4) - 2a(n-5) for n >= 5, with
initial values a(0..4) = 2, 4, 8, 14, 26 (the entry prints 13 for a(3)). -/
def a : ℕ → ℤ
  | 0 => 2
  | 1 => 4
  | 2 => 8
  | 3 => 14
  | 4 => 26
  | n + 5 => a (n + 4) + a (n + 3) + 3 * a (n + 1) - 2 * a n

/-- One application of the mapping 00 -> 1000, 10 -> 0001 (StringReplace, read from the left). -/
def step : List Bool → List Bool
  | false :: false :: rest => true :: false :: false :: false :: step rest
  | true :: false :: rest => false :: false :: false :: true :: step rest
  | x :: rest => x :: step rest
  | [] => []

/-- The n-th iterate of the mapping, starting with 00. -/
def w : ℕ → List Bool
  | 0 => [false, false]
  | n + 1 => step (w n)

/-- The corrected claim: a(n) is the number of letters of the n-th iterate, for all n >= 0. -/
theorem main : ∀ n : ℕ, a n = ((w n).length : ℤ) := by
  sorry

end OMA.S_oeis_a288925_c2
