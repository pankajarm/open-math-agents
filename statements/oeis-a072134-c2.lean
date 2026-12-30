-- corrects: oeis-a072134
import Mathlib

/-!
# A072134, corrected edition: Barker's conjectures from the greedy definition

Source: https://oeis.org/A072134
Credit: @pankajarm

The entry (Floor van Lamoen, 2002, offset 0) is named: second generation sequence in which
each number is skipped that can be written as sum of distinct previous entries. To make the
first generation we start with all natural numbers: this gives the powers of 2 (A000079).
For the second generation we start with the natural numbers from which are removed the
numbers of the first generation. Data: 3, 5, 6, 7, 17, 19, 53, 55, 161, 163, 485, 487, ...

Its formula section says, without proof, that a_n is the union of {3, 6}, the numbers v_n
with v_0 = 5, v_n = 3*v_(n-1) + 2, and the numbers u_n = 2 + v_n, and then has, marked as
conjectures, from Colin Barker (Sep 09 2017):

  G.f.: (3 + 8*x + 2*x^2 - 11*x^3 - 9*x^4 - 3*x^5) / ((1 + x)*(1 - 3*x^2)).
  a(n) = -(-1)^n + 3^((n-1)/2)*(1-(-1)^n + sqrt(3) + (-1)^n*sqrt(3)) for n>2.
  a(n) = -a(n-1) + 3*a(n-2) + 3*a(n-3) for n>5.

What the earlier edition did: it defined a(n) by the formula-section description (the union
with v and u) and proved Barker's three lines for that, so the greedy rule of the name never
entered. The site's review says so, and the site asks for a proof from the definition.

This edition defines the sequence by the greedy rule: a(0) = 3 (1 and 2 are powers of 2),
and a(n+1) is the smallest integer greater than a(n) that is neither a power of 2 nor a sum
of distinct terms among a(0), ..., a(n). Distinct terms are given by a finite set of distinct
indices below n+1 (the sequence is increasing, so this is the same). The theorem says that
exactly one sequence obeys the rule and that it satisfies Barker's three conjectures, each
written as in the earlier edition: the generating function as a product (the denominator has
constant coefficient 1), the closed form in the reals with real exponent (n-1)/2, and the
recurrence with the entry's bounds.

Earlier work: the earlier edition and its proof (@rgoldman73-dev statement, proof by
@Genbox, upstream PR 42520) derive the three lines from the formula-section description;
that derivation is reused in the proof file. The step from the greedy rule to that
description is not proved in the entry.
-/

namespace OMA.S_oeis_a072134_c2

/-- `m` is a sum of distinct terms among `a 0, ..., a (n-1)`. -/
def IsSum (a : ℕ → ℕ) (n m : ℕ) : Prop :=
  ∃ s : Finset ℕ, s ⊆ Finset.range n ∧ ∑ i ∈ s, a i = m

/-- `m` may be kept after `a 0, ..., a (n-1)`: it is neither a power of 2 nor a sum of
distinct earlier terms. -/
def Kept (a : ℕ → ℕ) (n m : ℕ) : Prop :=
  (¬ ∃ k : ℕ, m = 2 ^ k) ∧ ¬ IsSum a n m

/-- The greedy rule of the second generation. -/
def IsSecondGeneration (a : ℕ → ℕ) : Prop :=
  a 0 = 3 ∧ ∀ n : ℕ, a n < a (n + 1) ∧ Kept a (n + 1) (a (n + 1)) ∧
    ∀ m : ℕ, a n < m → m < a (n + 1) → ¬ Kept a (n + 1) m

open PowerSeries in
/-- Exactly one sequence obeys the greedy rule, and it satisfies Barker's three conjectures. -/
theorem main :
    (∃! a : ℕ → ℕ, IsSecondGeneration a) ∧
    ∀ a : ℕ → ℕ, IsSecondGeneration a →
      ((1 + X) * (1 - 3 * X ^ 2) * mk (fun n => (a n : ℤ)) =
        (3 + 8 * X + 2 * X ^ 2 - 11 * X ^ 3 - 9 * X ^ 4 - 3 * X ^ 5 : PowerSeries ℤ)) ∧
      (∀ n : ℕ, 2 < n →
        (a n : ℝ) = -(-1 : ℝ) ^ n + (3 : ℝ) ^ (((n : ℝ) - 1) / 2) *
          (1 - (-1 : ℝ) ^ n + Real.sqrt 3 + (-1 : ℝ) ^ n * Real.sqrt 3)) ∧
      (∀ n : ℕ, 5 < n → (a n : ℤ) = -(a (n - 1) : ℤ) + 3 * a (n - 2) + 3 * a (n - 3)) := by
  sorry

end OMA.S_oeis_a072134_c2
