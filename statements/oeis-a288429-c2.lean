-- corrects: oeis-a288429
import Mathlib.Data.Nat.Basic

/-!
# Binary replacement lengths in A288429, with the map 00 -> 0101, 10 -> 100 of A288426

Source: https://oeis.org/A288429
Credit: corrected version by @pankajarm.

Entry A288429 (Clark Kimberling, Jun 11 2017), offset 0:
a(n) = 2*a(n-1) - a(n-2) + a(n-3) - a(n-4), where a(0) = 2, a(1) = 4, a(2) = 5, a(3) = 6.
Data: 2, 4, 5, 6, 9, 13, 18, 26, 38, 55, 80, 117, 171, 250, 366, 536, 785, 1150, 1685, 2469, ...
Comment, as the entry prints it: Conjecture: a(n) is the number of letters (0's and 1's) in the
n-th iteration of the mapping 00->0101, 1->100, starting with 00; see A288426.
Entry A288426 (Clark Kimberling, Jun 10 2017): Fixed point of the mapping 00->0101, 10->100,
starting with 00.

Modeling notes:
* Words are lists of Booleans, false for the letter 0 and true for the letter 1.
* Each pass reads the old word from left to right, consuming nonoverlapping matches of 00 and 10;
  a letter at which neither pair starts is copied unchanged. So 00 becomes 0101, then 01001,
  then 010001, then 010001011, of lengths 2, 4, 5, 6, 9.
* reference is the sequence A288429 itself, defined by its recurrence and initial values, and
  word n is the n-th iterate of the pass, starting with 00.

What changed. The former edition followed the printed comment, in which the second rule is
1 -> 100. With that rule the second iterate of 00 has 8 letters, against a(2) = 5, so the
former edition was refuted at n = 2. The comment cites A288426, whose map is 00 -> 0101,
10 -> 100, and with that map the lengths agree with the data. This edition states the conjecture
for the map of A288426: only the function rewrite differs from the former edition (the rule for
the letter 1 is replaced by the rule for the pair 10, and a letter 1 not followed by 0 is
copied). The definitions of reference and word and the form of the main statement are unchanged.
The site's review entry for the former edition cites Ashburn, Zenodo record 23407381 (Oct 2026),
as having already identified this misprint and proved the intended version.
-/

namespace OMA.S_oeis_a288429_c2

def reference : ℕ → ℤ
  | 0 => 2
  | 1 => 4
  | 2 => 5
  | 3 => 6
  | n+4 => 2 * reference (n+3) - reference (n+2) + reference (n+1) - reference n

/-- One pass of the map 00 -> 0101, 10 -> 100, read from left to right. -/
def rewrite : List Bool → List Bool
  | [] => []
  | [b] => [b]
  | true :: false :: w => [true, false, false] ++ rewrite w
  | false :: false :: w => [false, true, false, true] ++ rewrite w
  | b :: true :: w => b :: rewrite (true :: w)

def word : ℕ → List Bool
  | 0 => [false, false]
  | n+1 => rewrite (word n)

theorem main : ∀ n : ℕ, ((word n).length : ℤ) = reference n := by
  sorry

end OMA.S_oeis_a288429_c2
