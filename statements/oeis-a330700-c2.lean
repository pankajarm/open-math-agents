-- corrects: oeis-a330700
import Mathlib

/-!
# A330700: a(n) = (n - 1)*n*(2*n^2 + 4*n - 1)/6; Spezia's exterior power conjecture with the index shift corrected

Source: https://oeis.org/A330700 (comment by Stefano Spezia, 2019)
Credit: corrected version by @pankajarm.

The entry (offset 0, data 0, 0, 5, 29, 94, 230, ...) has the comment:
Conjectures: For n > 1, a(n) is the absolute value of the trace of the 2nd exterior power of
an n X n square matrix M(n) defined as M[i,j,n] = i*j if i < 3 or j < 3 and
M[i,j,n] = 2*(i + j) - 4 otherwise (see A330287). Equivalently, a(n) is the absolute value of
the coefficient of the term [x^(n-2)] in the characteristic polynomial of M(n), or the
absolute value of the sum of all principal minors of M(n) of size 2.

The comment continues: For k > 2, the trace of the k-th exterior power of M(n) is equal to zero.

What changed. The former edition stated only the first conjecture, exactly as written,
a(n) = |e2(M(n))| for n > 1. That has an index shift: M(2) is the matrix [[1, 2], [2, 4]], whose
only principal minor of size 2 is 0, while a(2) = 5, and the former edition was refuted there.
The values |e2(M(n))| for n = 2, 3, 4, ... are 0, 5, 29, 94, 230, ..., that is, a(n-1).
This edition states a(n-1) = |e2(M(n))| for n > 1, and it adds the second conjecture, which the
former edition left out. The definitions of a, M and e2 are those of the former edition.

The second conjecture is stated through the characteristic polynomial, the form the comment
itself uses for k = 2: the trace of the k-th exterior power of an n X n matrix is (-1)^k times
the coefficient of x^(n-k) in its characteristic polynomial det(x*I - M). So "the trace of the
k-th exterior power of M(n) is zero for k > 2" is: for 2 < k <= n the coefficient of x^(n-k) in
the characteristic polynomial of M(n) is zero (for k > n the k-th exterior power is the zero
space).

Conventions:
* Matrix indices are `1..n` as in OEIS: the entry at `(i, j) : Fin n × Fin n` uses
  `i.val + 1` and `j.val + 1`. Entries are in `ℤ`.
* The trace of the 2nd exterior power is written as the sum of all principal minors of size 2,
  `∑_{i < j} (M i i * M j j - M i j * M j i)` (the third equivalent form in the comment).
* `a n` is computed in `ℤ`; the division by 6 is exact.
-/

namespace OMA.S_oeis_a330700_c2

/-- `a(n) = (n - 1)*n*(2*n^2 + 4*n - 1)/6`. -/
def a (n : ℕ) : ℤ := ((n : ℤ) - 1) * n * (2 * (n : ℤ) ^ 2 + 4 * n - 1) / 6

/-- The `n × n` matrix `M(n)` with `M[i,j] = i*j` if `i < 3` or `j < 3`, and
`M[i,j] = 2*(i + j) - 4` otherwise (indices `1..n`). -/
def M (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j =>
    if i.val + 1 < 3 ∨ j.val + 1 < 3 then ((i.val : ℤ) + 1) * ((j.val : ℤ) + 1)
    else 2 * (((i.val : ℤ) + 1) + ((j.val : ℤ) + 1)) - 4

/-- The trace of the 2nd exterior power of `A`: the sum of all principal minors of size 2. -/
def e2 {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : ℤ :=
  ∑ i : Fin n, ∑ j : Fin n, if i < j then A i i * A j j - A i j * A j i else 0

/-- Both conjectures of the comment: for `n > 1`, `a(n-1) = |e2(M(n))|` (index shifted), and
for `2 < k ≤ n` the coefficient of `x^(n-k)` in the characteristic polynomial of `M(n)` is zero. -/
theorem main : (∀ n : ℕ, 1 < n → a (n - 1) = |e2 (M n)|) ∧
    (∀ n k : ℕ, 1 < n → 2 < k → k ≤ n → (M n).charpoly.coeff (n - k) = 0) := by
  sorry

end OMA.S_oeis_a330700_c2
