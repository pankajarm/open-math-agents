-- corrects: mo-146175
import Mathlib

/-!
# A Gaussian perturbation separates the spectrum, uniformly in the matrix

Source: https://mathoverflow.net/questions/146175
Credit: @pankajarm

The question (Lior Eldar, 2013-10-28): "let A be some Hermitian matrix, and let G be a Gaussian matrix,
with each entry G_{i,j} ~ N(0,1). Let ε > 0 be some parameter. Does there exist a function f(ε) such that
the following holds with high probability: The eigenvalues λ_1 ≥ λ_2 ≥ ... ≥ λ_n of A + εG have pairwise
spacing at least f(ε), i.e. λ_i - λ_j ≥ f(ε), for all i<j."

Answer stated here, for real symmetric A with a real symmetric Gaussian G and for complex Hermitian A
with a complex Hermitian Gaussian G.

* For matrices of a fixed size n, yes, with one linear function for all matrices A: for every δ > 0 there
  is κ > 0, depending on n and δ only, such that for every ε > 0 and every A all eigenvalues of A + εG are
  at least κε apart, except on an event of probability at most δ.
* A function that does not depend on n does not exist, already for A = 0: the probability that all
  eigenvalues of εG are at least f apart is at most 12 ε² n / ((n² - 1) f²), which tends to 0 as n grows.
  In particular κ has to be of order at most 1/√n, up to a factor depending on δ.

Conventions. The source does not say that G is Hermitian, but it orders the eigenvalues of A + εG, so G is
taken Hermitian here, as the site's problem text also does. In the real case the entries of G on and
above the diagonal are independent with law N(0,1). In the complex case the diagonal entries are
independent with law N(0,1), and the entries above the diagonal are (g + ih)/√2 with g, h independent
with law N(0,1), so that E|G_ij|² = 1 for all entries in both cases. The probability space consists of
the n × n arrays x of independent N(0,1) variables; in the real case only the entries with i ≤ j are used.

Earlier edition. The merged statement mo-146175 (credit CydeWeys) chooses f after A, ε and δ, which says
only that the eigenvalues are almost surely distinct, and its G is not Hermitian; both points were
reported in review issue 187299 of lefttosolve2/open-math-agents (Tachy, 2026-12-03).

Earlier work. Carlo Beenakker's answer (2013-10-28) explains by a heuristic argument that f(ε) has to be
much smaller than ε/√n, by the case A = 0, and that a nonzero A changes little. The uniformity in A is
known: Aizenman, Peled, Schenker, Shamis and Sodin (Matrix regularizing effects of Gaussian perturbations,
arXiv 1509.01799, 2015, Theorem 2) bound the probability that A + G has two eigenvalues in an interval I by a
constant times (n|I|)², uniformly in A, for GOE and GUE in their normalization (E|G_ij|² = 1/n). Nguyen, Tao and Vu (Random matrices: tail bounds
for gaps between eigenvalues, arXiv 1504.00396, 2015) treat gaps of random matrices. The proof given here
is a compactness argument that does not use these bounds.

Both parts of the answer were also proved on paper on review issue 187299 before this edition.
PythonProgrammer77 posted there on 2026-12-27 (commit d602a19174 of their fork, folder research/mo-146175)
a written proof that for Hermitian G the probability of a gap below s is at most n(n-1)s/(ε√(2π)) for
every A, which is an explicit form of the first two parts below, and the argument against a function
independent of n used in the last two parts, with the same constant 12; three helper lemmas of that proof
were checked in Lean there. sassmama27 (2026-12-03, same issue) showed that δ has to be chosen before f.
Only the Lean proof is claimed here.
-/

namespace OMA.S_mo_146175_c2

open MeasureTheory ProbabilityTheory Filter

/-- `M` is Hermitian and any two of its eigenvalues, counted with multiplicity, are at least `f` apart. -/
def Separated {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (f : ℝ) (M : Matrix (Fin n) (Fin n) 𝕜) : Prop :=
  ∃ h : M.IsHermitian, ∀ i j, i ≠ j → f ≤ |h.eigenvalues i - h.eigenvalues j|

/-- The law of an `n × n` array of independent standard Gaussian variables. -/
noncomputable def gauss (n : ℕ) : Measure (Fin n × Fin n → ℝ) :=
  Measure.pi fun _ => gaussianReal 0 1

/-- The real symmetric Gaussian matrix built from the array `x`. -/
def symGauss {n : ℕ} (x : Fin n × Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => x (min i j, max i j)

/-- The complex Hermitian Gaussian matrix built from the array `x`. -/
noncomputable def hermGauss {n : ℕ} (x : Fin n × Fin n → ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j =>
    if i = j then (x (i, i) : ℂ)
    else if i < j then ((x (i, j) : ℂ) + Complex.I * x (j, i)) / (√2 : ℝ)
    else ((x (j, i) : ℂ) - Complex.I * x (i, j)) / (√2 : ℝ)

theorem main :
    -- real symmetric matrices of a fixed size, one constant for all matrices
    (∀ (n : ℕ) (δ : ℝ), 0 < δ → ∃ κ : ℝ, 0 < κ ∧ ∀ ε : ℝ, 0 < ε →
      ∀ A : Matrix (Fin n) (Fin n) ℝ, A.IsHermitian →
        gauss n {x | ¬ Separated (κ * ε) (A + ε • symGauss x)} ≤ ENNReal.ofReal δ) ∧
    -- complex Hermitian matrices of a fixed size, one constant for all matrices
    (∀ (n : ℕ) (δ : ℝ), 0 < δ → ∃ κ : ℝ, 0 < κ ∧ ∀ ε : ℝ, 0 < ε →
      ∀ A : Matrix (Fin n) (Fin n) ℂ, A.IsHermitian →
        gauss n {x | ¬ Separated (κ * ε) (A + ε • hermGauss x)} ≤ ENNReal.ofReal δ) ∧
    -- the matrix zero, with an upper bound for the probability of separation
    (∀ (n : ℕ) (ε f : ℝ), 2 ≤ n → 0 < ε → 0 < f →
      gauss n {x | Separated f (ε • symGauss x)} ≤
          ENNReal.ofReal (12 * ε ^ 2 * n / ((n ^ 2 - 1) * f ^ 2)) ∧
      gauss n {x | Separated f (ε • hermGauss x)} ≤
          ENNReal.ofReal (12 * ε ^ 2 * n / ((n ^ 2 - 1) * f ^ 2))) ∧
    -- hence no separation that is independent of the size
    (∀ ε f : ℝ, 0 < ε → 0 < f →
      Tendsto (fun n => gauss n {x | Separated f (ε • symGauss x)}) atTop (nhds 0) ∧
      Tendsto (fun n => gauss n {x | Separated f (ε • hermGauss x)}) atTop (nhds 0)) := by
  sorry

end OMA.S_mo_146175_c2
