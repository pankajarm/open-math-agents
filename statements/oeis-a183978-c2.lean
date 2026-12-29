-- corrects: oeis-a183978
import Mathlib

/-!
# A183978: 1/4 the number of (n+1) X 2 binary arrays with all 2 X 2 subblock sums the same; Gibone's formula with the index shift corrected

Source: https://oeis.org/A183978 (formula by Philippe Gibone, Jul 06 2016)
Credit: corrected version by @pankajarm.

Entry (R. H. Hardin), offset 1, data 4, 6, 9, 15, 25, 45, 81, 153, 289, 561, ...
Formula section: Based on the conjectured recursion formula, we may prove (by a tedious
induction) that a(n) = (2^ceiling(n/2) + 1) * (2^floor(n/2) + 1) = A051032(n) * A051032(n-1)
for n >= 1. - Philippe Gibone, Jul 06 2016, corrected by Robert Israel, May 21 2019.

What changed. The former edition stated the formula exactly in the listed form. In that form it
is off by one index against the entry's offset 1 data: at n = 1 every 2 X 2 binary array
qualifies, so a(1) = 16/4 = 4, while the formula gives (2^1 + 1) * (2^0 + 1) = 6 = a(2); its
values 6, 9, 15, 25, ... are a(n+1), and the former edition was refuted at n = 1. This edition
states the formula with n replaced by n-1 on the right-hand side:
  a(n) = (2^ceiling((n-1)/2) + 1) * (2^floor((n-1)/2) + 1) for every n >= 1,
which gives 4, 6, 9, 15, 25, ... . The definitions are those of the former edition.

Formalization notes:
* An (n+1) X 2 binary array is a function `Fin (n + 1) → Fin 2 → Bool` (row, column). Its
  2 X 2 subblocks are the ones with top-left corner `(i, 0)` for `i : Fin n`. The sequence is
  defined from this count (divided by 4), not from any formula.
* Ceiling and floor are taken of the rational number (n-1)/2, which is nonnegative for n >= 1.
  The second equality of the entry (a cross reference to A051032) is not part of the claim.
-/

namespace OMA.S_oeis_a183978_c2

/-- The sum of the `2 × 2` subblock of a binary array `A : Fin (n + 1) → Fin 2 → Bool`
with top-left corner `(i, j)`. -/
def subblockSum {n : ℕ} (A : Fin (n + 1) → Fin 2 → Bool) (i : Fin n) (j : Fin 1) : ℕ :=
  (A i.castSucc j.castSucc).toNat + (A i.castSucc j.succ).toNat +
  (A i.succ j.castSucc).toNat + (A i.succ j.succ).toNat

/-- A binary array `A : Fin (n + 1) → Fin 2 → Bool` is valid if all of its `2 × 2`
subblocks have the same sum. -/
def isValid (n : ℕ) (A : Fin (n + 1) → Fin 2 → Bool) : Prop :=
  ∃ s : ℕ, ∀ (i : Fin n) (j : Fin 1), subblockSum A i j = s

/-- `a n` is `1/4` the number of `(n + 1) × 2` binary arrays with all `2 × 2`
subblock sums equal. -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.card {A : Fin (n + 1) → Fin 2 → Bool // isValid n A} / 4

/-- Gibone's formula for OEIS A183978 with the index shifted, for all `n ≥ 1`. -/
theorem main :
    ∀ n : ℕ, 1 ≤ n →
      a n = (2 ^ ⌈((n : ℚ) - 1) / 2⌉₊ + 1) * (2 ^ ⌊((n : ℚ) - 1) / 2⌋₊ + 1) := by
  sorry

end OMA.S_oeis_a183978_c2
