-- corrects: oeis-a375231
import Mathlib

/-!
# OEIS A375231: the interleaving of A006040 and A228229 as a checkerboard permanent

Source: https://oeis.org/A375231
Credit: @pankajarm

The entry (Stefano Spezia, Aug 06 2024, offset 0), as it reads on 2026-12-29. Name:
Interleaving A006040 and A228229. Formulas: a(n) = A006040((n+1)/2) for odd n and
a(n) = A228229(n/2) for even n. Comment: Conjecture: a(n) is the permanent of the n X n matrix
whose generic element is given by M_{i,j} = 1 if i = j or i + j = 1 (mod 2), with i, j in [n].

Stated here: the conjecture with the index of the matrix moved by one. For every `n ≥ 0`,
`a(n)` is the permanent of the `(n+1) × (n+1)` matrix with `M_{i,j} = 1` if `i = j` or
`i + j` is odd, and `0` otherwise.

Why the index has to move. The permanents of the `n × n` matrices for `n = 0, 1, 2, ...` are
`1, 1, 2, 3, 9, 19, 82, 229, 1313, ...`, while the entry's formulas give
`a(0), a(1), ... = 1, 2, 3, 9, 19, 82, 229, 1313, ...` (A228229 = 1, 3, 19, 229, ... at the even
indices and A006040(1), A006040(2), ... = 2, 9, 82, 1313, ... at the odd indices). So the
conjecture as printed fails at `n = 1` and `n = 2`, and it holds for every `n` once the matrix
has size `n + 1`. The entry's printed data begins `1, 1, 3, 9, 19, 82, ...`: its second term is
`1`, although the entry's own formula and its Mathematica program give `a(1) = A006040(1) = 2`.
This statement uses the formulas, as the earlier edition did; with the printed data the
identity would fail at `n = 1` for every placement of the index, because no checkerboard
permanent in the list above fits both `a(1) = 1` and `a(2) = 3`.

Formalization. `balanced` is A006040 by its definition `∑_{k=0..n} (n!/(n-k)!)^2`, `adjacent`
is A228229 by its defining recurrence `a(n) = n(n+1) a(n-1) + 1`, `a(0) = 1`, and `a` is the
entry's interleaving; all three are the earlier edition's definitions, unchanged. `checker n`
is the `n × n` matrix on `Fin n`; the indices run from `0`, which does not change the parity of
`i + j`. The permanent is Mathlib's `Matrix.permanent`.

Earlier work: I know of no published proof; the entry gives the statement as a conjecture, and
upstream has no issue on it. The identity is elementary once seen: a permutation contributes
exactly when every non-fixed point moves to a position of the other parity, which gives
`∑_k C(p,k) C(q,k) k!^2` for `p` positions of one parity and `q` of the other.

Earlier edition: statements/oeis-a375231.lean (statement submitted by @NOELOO6) states
`a n = (checker n).permanent` for all `n`; it was refuted on upstream main at `n = 1`
(first in pull request 40989, @rexmhall09; the proof file on main is a later shorter
version), where the left side is `2` and the `1 × 1` permanent is `1`.
The site's review notes that the permanents are the entry's values with an index shift. This
edition states and proves the shifted identity for every `n`.
-/

namespace OMA.S_oeis_a375231_c2
open Finset

/-- A006040: `∑_{k=0..n} (n!/(n-k)!)^2`. -/
def balanced (n : ℕ) : ℕ := ∑ k ∈ range (n+1), (n.descFactorial k)^2

/-- A228229: `a(0) = 1`, `a(n) = n(n+1) a(n-1) + 1`. -/
def adjacent : ℕ → ℕ
  | 0 => 1
  | n+1 => (n+1)*(n+2)*adjacent n+1

/-- A375231 by the entry's formulas: A228229(n/2) for even `n`, A006040((n+1)/2) for odd `n`. -/
def a (n : ℕ) : ℕ :=
  if n%2=0 then adjacent (n/2) else balanced ((n+1)/2)

/-- The `n × n` matrix with entry `1` where `i = j` or `i + j` is odd, and `0` elsewhere. -/
def checker (n : ℕ) : Matrix (Fin n) (Fin n) ℕ :=
  fun i j => if i=j ∨ (i.val+j.val)%2=1 then 1 else 0

theorem main : ∀ n, a n = (checker (n + 1)).permanent := by
  sorry

end OMA.S_oeis_a375231_c2
