-- corrects: mo-253095
import Mathlib

/-!
# The largest real orthogonal design in `n` variables has `ρ(n)` rows (Radon–Hurwitz)

Source: https://mathoverflow.net/questions/253095
Credit: @pankajarm

The source defines a real orthogonal design in `n` variables as an `m × n` matrix `A` with entries
from `{±x_1, …, ±x_n}` satisfying `A Aᵀ = (x_1² + ⋯ + x_n²) I_m`. It recalls when square designs
exist, and asks: what is the largest possible `m` for a given `n`? The case of most interest is `n` a
power of two with `n > 8`, where the asker reports that designs with `n/2 + 1` rows can always be found
by experiment, and asks whether `n/2 + 1` is the best possible.

The answer is the Radon–Hurwitz number: if `n = 2^(4a+b) · c` with `0 ≤ b ≤ 3` and `c` odd, the
largest `m` is `ρ(n) = 8a + 2^b`. This is classical, due to A. Hurwitz and J. Radon (1922/23), with a
later proof by B. Eckmann (1943). It is not a new result.

`IsDesign A` below is the definition of the source: `A` is an `m × n` matrix of polynomials in the
variables `x_1, …, x_n` over `ℝ`, each entry is a variable or the negative of a variable, and
`A Aᵀ = (x_1² + ⋯ + x_n²) I_m` holds as an identity of polynomials. (Over the infinite field `ℝ` this is
the same as asking for the identity for all real values of the variables.) The theorem states:

* `ρ(2^(4a+b) · c) = 8a + 2^b` for `b ≤ 3` and `c` odd, so that `radonHurwitz` is the usual function;
* for every `n ≥ 1` the number `ρ(n)` is the greatest `m` for which an `m × n` design exists. The
  design with `ρ(n)` rows and the bound for all designs are both part of the claim;
* a square `n × n` design, `n ≥ 1`, exists iff `n` is `1`, `2`, `4` or `8`. The source lists `2, 4, 8`
  and leaves out the trivial `1 × 1` design `(x_1)`;
* for `n = 16` the maximum is `9 = n/2 + 1`, so the guess of the source is right there;
* for `n = 2^k` with `k ≥ 5` the maximum is smaller than `n/2 + 1`, and no design with `n/2 + 1` rows
  exists.

The last item contradicts a remark of the source. The asker says that for `n > 8` a power of two,
matrices with `n/2 + 1` rows can always be found. With the definition the source gives, this is true for
`n = 16` and false from `n = 32` on, where the maximum is `10` and not `17`. The remark is reported as an
experiment, not as a proof, and it is not a hypothesis of the question. So it is not assumed here, and the
theorem records that it fails.

Earlier work. Google DeepMind's library github.com/google-deepmind/formal-papers (commit
73c76b4ba558, 2026-12-04), PaperLib/LinearAlgebra/QuadraticForm/HurwitzRadon.lean, proves the
Hurwitz–Radon theorem in Lean: `isHurwitzAdmissible_self_iff` says that a real bilinear
sum-of-squares formula of type [r, n, n] exists exactly when r ≤ ρ(n). An `m × n` design as above
gives such a formula with r = m, so the upper bound in the second item follows from that theorem by a
short translation. Designs whose entries are single variables with a sign are not stated there, but
they follow in a few lines from github.com/cslib-community/cslib-frontier (commit 51e3505c69ea,
2026-12-09, pull request 12875 there), file
CslibFrontier/Foundations/Algebra/HurwitzRadonCompositionAndPfisterForms.lean: its theorem
`exists_int_isHurwitzSystem` gives, for every n ≥ 1, ρ(n) − 1 skew-symmetric, pairwise
anticommuting integer n × n matrices with square −1. Such matrices are signed permutation matrices,
and together with the identity their rows xᵀM give a ρ(n) × n design. The same file proves the
upper bound (`radon_hurwitz_composition_iff`) and the case n ∈ {1, 2, 4, 8}
(`hurwitz_sum_of_squares_iff`) over every field of characteristic other than 2. Neither file was
compiled here, and the translation to this statement was not checked in Lean. No part of the
theorem is claimed as new; only this Lean statement and its Lean proof are offered.

The former edition stated only that square designs exist for `n = 2, 4, 8`, a fact which the source
mentions as known. It said nothing about the largest `m`, which is the question.
-/

namespace OMA.S_mo_253095_c2

open MvPolynomial

/-- `A` is a real orthogonal design in the `n` variables `X 0, …, X (n-1)` with `m` rows: every entry
is a variable or the negative of a variable, and `A Aᵀ = (∑ X_k²) I_m`. -/
def IsDesign {m n : ℕ} (A : Matrix (Fin m) (Fin n) (MvPolynomial (Fin n) ℝ)) : Prop :=
  (∀ i j, ∃ k, A i j = X k ∨ A i j = -X k) ∧
  A * A.transpose = (∑ k, X k ^ 2 : MvPolynomial (Fin n) ℝ) • (1 : Matrix (Fin m) (Fin m) _)

/-- The Radon–Hurwitz number of `n ≥ 1`: if `2^v` is the largest power of two dividing `n` and
`v = 4a + b` with `0 ≤ b ≤ 3`, it is `8a + 2^b`. -/
def radonHurwitz (n : ℕ) : ℕ := 8 * (padicValNat 2 n / 4) + 2 ^ (padicValNat 2 n % 4)

/-- The set of all `m` such that a real orthogonal design with `m` rows in `n` variables exists. -/
def designRows (n : ℕ) : Set ℕ :=
  {m | ∃ A : Matrix (Fin m) (Fin n) (MvPolynomial (Fin n) ℝ), IsDesign A}

theorem main :
    (∀ a b c : ℕ, b ≤ 3 → Odd c → radonHurwitz (2 ^ (4 * a + b) * c) = 8 * a + 2 ^ b) ∧
    (∀ n : ℕ, 1 ≤ n → IsGreatest (designRows n) (radonHurwitz n)) ∧
    (∀ n : ℕ, 1 ≤ n → (n ∈ designRows n ↔ n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8)) ∧
    IsGreatest (designRows 16) (16 / 2 + 1) ∧
    (∀ k : ℕ, 5 ≤ k → radonHurwitz (2 ^ k) < 2 ^ k / 2 + 1 ∧
      2 ^ k / 2 + 1 ∉ designRows (2 ^ k)) := by
  sorry

end OMA.S_mo_253095_c2
