-- corrects: mo-420531
import Mathlib

/-!
# For which moduli `R` does reduction modulo `R` commute with the gcd?

Source: https://mathoverflow.net/questions/420531
Credit: @pankajarm

What the source asks. `K` is a finite field and `P, Q, R ∈ K[x]`. On what necessary and
sufficient condition on `R` does one have
`gcd (P, Q) mod R = gcd (P mod R, Q mod R)`,
where `mod R` is the remainder of the Euclidean division by `R` and `gcd` is the monic
greatest common divisor?

What is stated here. The condition on `R` alone under which the identity holds for all `P`
and `Q`. For a nonzero `R` it holds for all `P, Q ∈ K[x]` if and only if `R` is a unit (a
nonzero constant), or `K` is the field with two elements and `R` is one of `x`, `x + 1`,
`x ^ 2 + x`.

Why an edition. The former edition fixes `P` and `Q` and its condition reads "`R` divides `P`
and `Q`, or `d = gcd (P, Q) mod R` is monic, divides both remainders and leaves coprime
quotients". That is the definition of "`d` is the monic gcd of the two remainders" written
out, and not a condition on `R` (review issue 362907 by eltociear, 2026-12-25, which reports
the defect and gives no corrected answer).

Conventions and reading choices.
* The source does not say whether `P` and `Q` are given or arbitrary. The question asks for a
  condition on `R`, so the reading here is "for all `P` and `Q`".
* `gcd` is Mathlib's normalized gcd on `K[X]`: monic when `P` and `Q` are not both zero, and
  `gcd 0 0 = 0`. `P % R` is the remainder, of degree less than the degree of `R`.
* `R ≠ 0` is assumed, because Euclidean division by `0` is not defined in the source.
* `Nat.card K = 2` says that `K` is the field with two elements.

Earlier work. The question has no answer on MathOverflow. Its two comments concern given `P`
and `Q`: Max Alekseyev notes that if `gcd (P, Q)` divides `R` then the left side divides the
right side, and Dattier compares the degree of `R` with those of `P` and `Q`.
-/

open Polynomial

namespace OMA.S_mo_420531_c2

/-- For a nonzero polynomial `R` over a finite field `K`, taking remainders modulo `R` commutes
with the monic gcd of every pair `P, Q` exactly when `R` is a nonzero constant, or `K` has two
elements and `R` is `X`, `X + 1` or `X ^ 2 + X`. -/
theorem main : ∀ (K : Type) [Field K] [Finite K] [DecidableEq K] (R : K[X]), R ≠ 0 →
    ((∀ P Q : K[X], gcd P Q % R = gcd (P % R) (Q % R)) ↔
      IsUnit R ∨ (Nat.card K = 2 ∧ (R = X ∨ R = X + 1 ∨ R = X ^ 2 + X))) := by sorry

end OMA.S_mo_420531_c2
