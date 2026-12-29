-- corrects: oeis-a212344
import Mathlib

/-!
# OEIS A212344: the top coefficient of the marked mesh pattern polynomial Q_{n,132}^{(0,3,0,0)}(x)

Source: https://oeis.org/A212344 (N. J. A. Sloane, 2012), from S. Kitaev, J. Remmel and
M. Tiefenbruck, Marked mesh patterns in 132-avoiding permutations I, arXiv:1201.6243.

Credit: @pankajarm

For a permutation sigma of {1, ..., n} and a position i, quadrant II of the point (i, sigma_i)
holds the points (j, sigma_j) with j < i and sigma_j > sigma_i. The entry's a(n), n >= 3, is the
coefficient of x^(n-3) in Q_{n,132}^{(0,3,0,0)}(x), that is the number of 132-avoiding permutations
of {1, ..., n} in which exactly n - 3 positions have at least 3 points in quadrant II (the pattern
(0,3,0,0) asks nothing of quadrants I, III and IV). Below, permutations act on `Fin n`
(positions and values 0, ..., n - 1), `quadII` is the quadrant II count, `mmp` the number of
positions with at least 3 such points, and `a n` the number of 132-avoiding permutations with
`mmp + 3 = n` (so `a n = 0` for n < 3, where the entry has no term).

The merged statement oeis-a212344 left the permutations out and proved only an identity of the
Catalan generating function. This edition states the entry's three conjectures for the sequence
defined from the permutations:

* Peter Bala's remark (2013) that the sequence is 5 times the Catalan numbers, a(n+3) = 5 C(n);
* R. J. Mathar's recurrence (2012), (n-2) a(n) = 2 (2n-7) a(n-1) for n >= 4;
* Sergei N. Gladkovskii's lines (2013): the generating function sum a(n+3) x^n is
  5 (1 - sqrt(1-4x))/(2x); it is 5 T(0) with T(k) = 1 - x/(x - 1/T(k+1)); and it is 10/T(0) with
  T(k) = 2x(2k+1) + k + 2 - 2x(k+2)(2k+3)/T(k+1).

How the lines are read. The square root is the power series S with S^2 = 1 - 4x and constant
term 1 (one exists), and the claim is 2x G = 5 (1 - S). The continued fractions are read over the
field of rational numbers in the ring of formal power series, where `⁻¹` is the inverse of a
series with nonzero constant term (and 0 otherwise). Each is stated in two parts: a sequence of
series T(0), T(1), ... satisfying the recurrence at every level exists; and for every K and every
sequence T that satisfies the recurrence at the levels k < K only (so the fraction is cut at
depth K and its innermost term T(K) is any series at all), the coefficients of x^n for n < K of
5 T(0), respectively 10/T(0), are a(n+3). So every truncation of the fraction, whatever is put in
its last place, agrees with the generating function to the order of its depth; in particular a
full solution T has 5 T(0), respectively 10/T(0), equal to the generating function.

Earlier work. Kitaev, Remmel and Tiefenbruck (arXiv:1201.6243, 2012), Theorem 13 part 1, state
and prove in prose that the top coefficient of Q_{n,132}^{(0,k,0,0)}(x) is C(k) C(n-k), by placing
the k largest values first; for k = 3 this is a(n) = 5 C(n-3), which gives every claim here, so
the mathematics is theirs and this edition claims only the Lean formalisation. That 132-avoiding
permutations are counted by the Catalan numbers is classical (Knuth). The merged statement and
proof of oeis-a212344 (Volkopat, upstream pull requests 40083 and 44613, 2026-11-28) treat the
second continued fraction for the Catalan series alone; CydeWeys's upstream review issue 232751
(2026-12-09) pointed out that the permutations were left out. The sibling entry oeis-a212346
(xor2k, upstream pull request 51180) formalises the constant coefficient of Q_{n,132}^{(0,4,0,0)}
with a similar quadrant II definition.
-/

namespace OMA.S_oeis_a212344_c2

open PowerSeries

/-- `σ` avoids the pattern 132: no positions `i < j < k` with `σ i < σ k < σ j`. -/
def Avoids132 {n : ℕ} (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ i j k : Fin n, i < j → j < k → ¬ (σ i < σ k ∧ σ k < σ j)

/-- The number of points of the graph of `σ` in quadrant II of the point at position `i`:
positions `j < i` with `σ j > σ i`. -/
def quadII {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) : ℕ :=
  (Finset.univ.filter (fun j : Fin n => j < i ∧ σ i < σ j)).card

/-- The number of positions matching the marked mesh pattern (0,3,0,0): at least 3 points in
quadrant II. -/
def mmp {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => 3 ≤ quadII σ i)).card

/-- A212344: the number of 132-avoiding permutations of `n` points with exactly `n - 3`
positions matching the pattern. -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.card {σ : Equiv.Perm (Fin n) // Avoids132 σ ∧ mmp σ + 3 = n}

/-- The generating function of the entry, `∑ a(n+3) x^n`. -/
noncomputable def G : ℚ⟦X⟧ := PowerSeries.mk (fun n => (a (n + 3) : ℚ))

/-- One level of Gladkovskii's first continued fraction, `1 - x/(x - 1/t)`. -/
noncomputable def step1 (t : ℚ⟦X⟧) : ℚ⟦X⟧ := 1 - X * (X - t⁻¹)⁻¹

/-- Level `k` of Gladkovskii's second continued fraction,
`2x(2k+1) + k + 2 - 2x(k+2)(2k+3)/t`. -/
noncomputable def step2 (k : ℕ) (t : ℚ⟦X⟧) : ℚ⟦X⟧ :=
  C (2 * (2 * (k : ℚ) + 1)) * X + C ((k : ℚ) + 2)
    - C (2 * ((k : ℚ) + 2) * (2 * (k : ℚ) + 3)) * X * t⁻¹

theorem main :
    (∀ n : ℕ, a (n + 3) = 5 * catalan n) ∧
    (∀ n : ℕ, 4 ≤ n → ((n : ℤ) - 2) * (a n : ℤ) = 2 * (2 * (n : ℤ) - 7) * (a (n - 1) : ℤ)) ∧
    (∃ S : ℚ⟦X⟧, S ^ 2 = 1 - C 4 * X ∧ constantCoeff S = 1) ∧
    (∀ S : ℚ⟦X⟧, S ^ 2 = 1 - C 4 * X → constantCoeff S = 1 → C 2 * X * G = C 5 * (1 - S)) ∧
    (∃ T : ℕ → ℚ⟦X⟧, ∀ k, T k = step1 (T (k + 1))) ∧
    (∀ (K : ℕ) (T : ℕ → ℚ⟦X⟧), (∀ k, k < K → T k = step1 (T (k + 1))) →
      ∀ n, n < K → coeff n (C 5 * T 0) = (a (n + 3) : ℚ)) ∧
    (∃ T : ℕ → ℚ⟦X⟧, ∀ k, T k = step2 k (T (k + 1))) ∧
    (∀ (K : ℕ) (T : ℕ → ℚ⟦X⟧), (∀ k, k < K → T k = step2 k (T (k + 1))) →
      ∀ n, n < K → coeff n (C 10 * (T 0)⁻¹) = (a (n + 3) : ℚ)) := by
  sorry

end OMA.S_oeis_a212344_c2
