-- corrects: oeis-a302689
import Mathlib

/-!
# A302689: a(n) = 4 + 2^n - 4*n and the array count A258547, with the index shift corrected

Sources: https://oeis.org/A302689 and https://oeis.org/A258547
Credit: corrected version by @pankajarm.

Formula line of A302689 (the entry is by Eric W. Weisstein, Apr 11 2018; offset 1):
  a(n) = A258547(n-5) for n > 5 (conjectured).
A258547 (offset 1, by R. H. Hardin) is the number of (n+1)X(1+1) 0..1 arrays with every 2X2
subblock ne-sw antidiagonal difference nondecreasing horizontally and nw+se diagonal sum
nondecreasing vertically; its data begin 16, 44, 104, 228, 480, 988. `hardin n m` counts the
(n+1)X(m+1) arrays x of 0..1 with these two properties. For the subblock with top left corner
(i, j), i < n, j < m, the ne-sw antidiagonal difference is x(i, j+1) - x(i+1, j) and the nw+se
diagonal sum is x(i, j) + x(i+1, j+1). Nondecreasing horizontally means that the difference does
not decrease from the subblock at (i, j) to the subblock at (i, j+1); nondecreasing vertically
means that the sum does not decrease from the subblock at (i, j) to the subblock at (i+1, j).
A258547(n) is `hardin n 1`. The values of 4 + 2^n - 4*n are integers, so a(n) is computed in ℤ.

What changed. The former edition stated the line as printed, a(n) = A258547(n-5) for n > 5.
That fails at once: a(6) = 4 + 64 - 24 = 44, while A258547(1) = 16, and the former edition was
refuted there. The printed index is off by one. The data of A258547, 16, 44, 104, 228, ..., are
a(5), a(6), a(7), a(8), ..., so the relation between the two sequences is
a(n) = A258547(n-4) for n > 4, which is also what the closed form in A258547
(a(n) = 16*2^n - 4*n - 12, M. Somos, Oct 14 2020) gives. This edition states that relation, for
every n > 4; the definitions are unchanged.
-/

namespace OMA.S_oeis_a302689_c2

/-- A302689(n) = 4 + 2^n - 4n. -/
def a (n : ℕ) : ℤ := 4 + 2 ^ n - 4 * n

/-- The entry of the array x in row i and column j, as an integer (0 outside the array). -/
def entry {n m : ℕ} (x : Fin (n + 1) → Fin (m + 1) → Fin 2) (i j : ℕ) : ℤ :=
  if h : i < n + 1 ∧ j < m + 1 then ((x ⟨i, h.1⟩ ⟨j, h.2⟩ : ℕ) : ℤ) else 0

/-- The two conditions of A258547 on an (n+1)X(m+1) array of 0..1. -/
abbrev Good {n m : ℕ} (x : Fin (n + 1) → Fin (m + 1) → Fin 2) : Prop :=
  (∀ i ∈ Finset.range n, ∀ j ∈ Finset.range (m - 1),
      entry x i (j + 1) - entry x (i + 1) j ≤ entry x i (j + 2) - entry x (i + 1) (j + 1)) ∧
    (∀ i ∈ Finset.range (n - 1), ∀ j ∈ Finset.range m,
      entry x i j + entry x (i + 1) (j + 1) ≤ entry x (i + 1) j + entry x (i + 2) (j + 1))

/-- The number of (n+1)X(m+1) arrays of 0..1 with the two conditions. -/
def hardin (n m : ℕ) : ℕ :=
  (Finset.univ.filter (fun x : Fin (n + 1) → Fin (m + 1) → Fin 2 => Good x)).card

/-- A258547(n), n >= 1. -/
def A258547 (n : ℕ) : ℕ := hardin n 1

/-- The corrected relation: a(n) = A258547(n-4) for n > 4. -/
theorem main : ∀ n : ℕ, 4 < n → a n = (A258547 (n - 4) : ℤ) := by
  sorry

end OMA.S_oeis_a302689_c2
