-- corrects: mo-429175
import Mathlib

/-!
# Smallest combination in a pencil of quadrics giving an isotropic form

Source: https://mathoverflow.net/questions/429175
Credit: @pankajarm

The source takes two integral ternary quadratic forms `A` and `B` (integral means that their symmetric
matrices have integer entries) of discriminants `a` and `b`, and asks for the best possible general
bound, in terms of `a` and `b`, for integers `u`, `v` such that the form `u A - v B` is isotropic over
`ℚ`, that is, has a nonzero rational zero. The problem text counts as a solution either such a bound
with a proof, or a proof that no bound depending only on `a` and `b` exists.

The theorem below says that no bound depending only on `a` and `b` exists. It has three parts.

1. For every pair `A`, `B` there are integers `u`, `v`, not both zero, such that `u A - v B` is
   isotropic over `ℚ`. So for every pair of forms there is a smallest such pair `(u, v)`, and the
   question about its size makes sense.
2. There are no functions `Φ`, `Ψ` of the two discriminants such that for all `A`, `B` some pair
   `(u, v) ≠ (0, 0)` with `|u| ≤ Φ(a, b)` and `|v| ≤ Ψ(a, b)` makes `u A - v B` isotropic over `ℚ`.
3. The reason, in explicit form: let `A = x² + y² + z²` (the identity matrix, of discriminant 1). For
   every `K` there is an integral form `B` of discriminant 1 such that `u A - v B` has no nonzero
   rational zero for any `(u, v) ≠ (0, 0)` with `|u| ≤ K` and `|v| ≤ K`.

Part 2 is the literal answer to the question and follows from part 3. The source page has no answer;
the answer and the forms behind part 3 are ours, and the accompanying proof checks them. There
`B = gᵀ g` for an integer matrix `g` of determinant 1 that is congruent to the identity modulo
`t = 8 · 2 ^ K`. Then the values of `B - A` at integer vectors are divisible by `2 t`, so a primitive
integral zero of `u A - v B` with `u ≠ v` forces `t` to divide `u - v`, which is impossible for
`|u|, |v| ≤ K`; and for `u = v` it would be a zero of `B - A`, which has none. (For `K ≥ 1` the form
`B` is not a multiple of `A`, since it has determinant 1 and part 3 excludes `(u, v) = (1, 1)`; so
`A` and `B` do span a pencil.)

The former edition stated only part 1, for all pairs of integer matrices. That statement contains no
bound and no discriminant, and it holds for a trivial reason (take `u = B(e)`, `v = A(e)` for a basis
vector `e`), so it did not address the question, which is how small `u` and `v` can be taken.

Conventions.
* A form is given by its symmetric integer matrix `M`, and its value at `x` is `∑ M i j * x i * x j`.
* The discriminant is the determinant of that matrix. Other normalizations multiply it by a fixed
  nonzero constant; this changes neither part 2 nor part 3, where both determinants are equal to 1.
* The pair `(u, v) = (0, 0)` is excluded, because the zero form is isotropic for a trivial reason.
* In part 2 the bounds for `u` and `v` are allowed to be two different real-valued functions.
* `A` and `B` are arbitrary integral forms, as in the source. No reduction condition is put on them.

Scope. The theorem does not say for which pairs `(a, b)` the smallest pair `(u, v)` stays bounded
over all forms with these discriminants. (It does for `a = 0` or `b = 0`: then `A` or `B` is itself
isotropic. Part 3 shows that it does not for `a = b = 1`.) It also gives no bound in terms of other
data of the two forms.
-/

namespace OMA.S_mo_429175_c2

/-- The ternary quadratic form with integer matrix `M` is isotropic over `ℚ`: there is a nonzero
rational vector `x` with `∑ M i j * x i * x j = 0`. -/
def IsotropicQ (M : Matrix (Fin 3) (Fin 3) ℤ) : Prop :=
  ∃ x : Fin 3 → ℚ, x ≠ 0 ∧ ∑ i, ∑ j, x i * (M i j : ℚ) * x j = 0

theorem main :
    (∀ A B : Matrix (Fin 3) (Fin 3) ℤ, A.IsSymm → B.IsSymm →
      ∃ u v : ℤ, (u ≠ 0 ∨ v ≠ 0) ∧ IsotropicQ (u • A - v • B)) ∧
    (¬ ∃ Φ Ψ : ℤ → ℤ → ℝ, ∀ A B : Matrix (Fin 3) (Fin 3) ℤ, A.IsSymm → B.IsSymm →
      ∃ u v : ℤ, (u ≠ 0 ∨ v ≠ 0) ∧ |(u : ℝ)| ≤ Φ A.det B.det ∧ |(v : ℝ)| ≤ Ψ A.det B.det ∧
        IsotropicQ (u • A - v • B)) ∧
    (∀ K : ℕ, ∃ B : Matrix (Fin 3) (Fin 3) ℤ, B.IsSymm ∧ B.det = 1 ∧
      ∀ u v : ℤ, (u ≠ 0 ∨ v ≠ 0) → |u| ≤ (K : ℤ) → |v| ≤ (K : ℤ) →
        ¬ IsotropicQ (u • (1 : Matrix (Fin 3) (Fin 3) ℤ) - v • B)) := by
  sorry

end OMA.S_mo_429175_c2
