-- corrects: oeis-a227054
import Mathlib

/-!
# A227054: all n for which no positive triangular number t makes n*t triangular

Source: https://oeis.org/A227054
Credit: @pankajarm

The source defines a(n) as the least triangular number t > 0 such that n*t is a triangular number, or 0 if
no such t exists, and lists the conjectured indices of zeros: 4, 9, 16, 25, 49, 64, 81, 121, 144, 169, 225,
256, 289, 361, 400, 441, 529, 576, 625, 729, ... The problem asks to determine all n ≥ 1 with a(n) = 0, and
in particular to prove that a(n) = 0 for each n in that list.

The former edition only stated, for 1 ≤ n ≤ 729, that a(n) = 0 exactly for the 20 listed values. That is a
finite check; it says nothing about n > 729 and gives no description of the zeros.

The theorem below has four parts.
1. For every n ≥ 1: a(n) = 0 if and only if n is a perfect square k ^ 2 for which the number k ^ 2 - 1 has
   no factorization k ^ 2 - 1 = d * e with d + e = 2 * k * x for an odd x ≥ 3. So no n that is not a
   perfect square is a zero, and for a square n = k ^ 2 the question is settled by looking at the finitely
   many divisor pairs of k ^ 2 - 1. (For k = 1 the pair d = 0, e = 6 qualifies, in accordance with
   a(1) = 1.)
2. Each of the 20 listed values is a zero.
3. For every k ≥ 6 with k ≡ 2 (mod 4), k ^ 2 is not a zero. (These are the squares missing from the list.)
4. 1225 = 35 ^ 2 is not a zero (1225 * 1 is the 49th triangular number). So the pattern suggested by the
   list, that k ^ 2 is a zero for every k ≥ 3 not congruent to 2 mod 4, does not continue: no description
   by a congruence condition on k of that kind is given here, and part 1 is the description that is proved.

Conventions. Triangular numbers are T j = j * (j + 1) / 2 for j ≥ 0 (the division is exact). A triangular
number t > 0 is T k with k ≥ 1. The product n * t may be any triangular number T j. `IsZero n` says that
a(n) = 0, that is, that no such t exists. In part 1 the factorization is written d * e + 1 = k ^ 2, which
avoids subtraction of natural numbers.
-/

namespace OMA.S_oeis_a227054_c2

/-- The `k`-th triangular number `k * (k + 1) / 2`. -/
def T (k : ℕ) : ℕ := k * (k + 1) / 2

/-- `a(n) = 0`: no triangular number `t = T k > 0` (that is, `k ≥ 1`) makes `n * t` a triangular
number `T j`. -/
def IsZero (n : ℕ) : Prop := ¬ ∃ k j : ℕ, 1 ≤ k ∧ n * T k = T j

/-- The 20 indices of zeros listed in the source. -/
def L : Finset ℕ :=
  {4, 9, 16, 25, 49, 64, 81, 121, 144, 169, 225, 256, 289, 361, 400, 441, 529, 576, 625, 729}

theorem main :
    (∀ n : ℕ, 1 ≤ n →
      (IsZero n ↔ ∃ k : ℕ, n = k ^ 2 ∧
        ¬ ∃ d e x : ℕ, d * e + 1 = k ^ 2 ∧ d + e = 2 * k * x ∧ 3 ≤ x ∧ x % 2 = 1)) ∧
    (∀ n ∈ L, IsZero n) ∧
    (∀ k : ℕ, 6 ≤ k → k % 4 = 2 → ¬ IsZero (k ^ 2)) ∧
    ¬ IsZero 1225 := by
  sorry

end OMA.S_oeis_a227054_c2
