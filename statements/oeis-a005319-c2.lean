-- corrects: oeis-a005319
import Mathlib

/-!
# Creighton Dement's identity for OEIS A005319, with the index slip corrected

Source: https://oeis.org/A005319

The entry has the formula line (Creighton Dement, Nov 17 2004, marked "conjectured")
`(-1)^(n+1) = A090390(n+1) + A001542(n+1) + A046729(n) - a(n)`, where `a = A005319`.

What changed. With the current offsets of the four entries (all `0`) the printed line is false at
every `n` (at `n = 0` it reads `-1 = 1 + 2 + 0 - 0`), and the former edition, which copies it
literally, was refuted at `n = 0`. The identity holds when the last term is read one index later,
`a(n+1)` instead of `a(n)`:
`(-1)^(n+1) = A090390(n+1) + A001542(n+1) + A046729(n) - A005319(n+1)` for every `n ≥ 0`
(`n = 0`: `-1 = 1 + 2 + 0 - 4`; `n = 1`: `1 = 9 + 12 + 4 - 24`). This is the corrected version named
in the site's review of the former edition, and it is the statement below. Only that index differs
from the former edition; the four definitions are unchanged.

Definitions (offset `0`, as in the entries):
* A005319: `0, 4, 24, 140, ...`, `a(n) = 6 a(n-1) - a(n-2)`.
* A090390: `1, 1, 9, 49, 289, ...`, `a(n) = 5 a(n-1) + 5 a(n-2) - a(n-3)`.
* A001542: `0, 2, 12, 70, ...`, `a(n) = 6 a(n-1) - a(n-2)`.
* A046729: `0, 4, 20, 120, ...`, expansion of `4x/((1+x)(1-6x+x^2))`, i.e.
  `a(n) = 5 a(n-1) + 5 a(n-2) - a(n-3)`.
-/

namespace OMA.S_oeis_a005319_c2

/-- OEIS A005319. -/
def a : ℕ → ℤ
  | 0 => 0
  | 1 => 4
  | n + 2 => 6 * a (n + 1) - a n

/-- OEIS A090390. -/
def a090390 : ℕ → ℤ
  | 0 => 1
  | 1 => 1
  | 2 => 9
  | n + 3 => 5 * a090390 (n + 2) + 5 * a090390 (n + 1) - a090390 n

/-- OEIS A001542. -/
def a001542 : ℕ → ℤ
  | 0 => 0
  | 1 => 2
  | n + 2 => 6 * a001542 (n + 1) - a001542 n

/-- OEIS A046729. -/
def a046729 : ℕ → ℤ
  | 0 => 0
  | 1 => 4
  | 2 => 20
  | n + 3 => 5 * a046729 (n + 2) + 5 * a046729 (n + 1) - a046729 n

theorem main : ∀ n : ℕ,
    (-1 : ℤ) ^ (n + 1) = a090390 (n + 1) + a001542 (n + 1) + a046729 n - a (n + 1) := by
  sorry

end OMA.S_oeis_a005319_c2
