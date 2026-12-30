-- corrects: mo-301063
import Mathlib

/-!
# Real parts of the eigenvalues of a compact operator and its self-adjoint part

Source: https://mathoverflow.net/questions/301063
Credit: corrected version by @pankajarm (former edition by @Genbox).

**The question.** For an n by n matrix A, Horn and Johnson (Topics in Matrix Analysis, 3.3.33)
state that the sum over i ≤ k of Re λ_i(A) is at most the sum over i ≤ k of λ_i((A + A*)/2), for
k = 1, ..., n, with equality for k = n. The asker wants to know whether this holds for compact
operators on a Hilbert space, for instance L²[a,b], that are neither positive nor self-adjoint;
they have the case k = 1, ask about every finite k, and note that for k = ∞ the sums may diverge.

**What is stated.** The answer is yes for every finite k, and the equality case does not survive.
1. For every compact operator A on a complex Hilbert space, the self-adjoint part (A + A*)/2 has
   exactly one decreasing list β of eigenvalues (`IsEigenvalueList`).
2. For every k and every choice z of k eigenvalues of A, repeated at most as often as their
   algebraic multiplicity, the sum of the Re z i is at most β 0 + ... + β (k-1). In particular
   this is so for the k eigenvalues with the largest real parts.
3. For k = ∞: for every family z of eigenvalues of A, finite or infinite, again with algebraic
   multiplicity, the sum of the positive parts of Re z i is at most the sum of all β i, as sums
   in [0, ∞], so nothing has to converge.
4. Equality at k = ∞ fails on L²[0,1]. The Volterra operator, V f (x) = the integral of f from
   0 to x, is compact and has no eigenvalue other than 0, so its eigenvalue sums are all 0, while
   the eigenvalues of (V + V*)/2 are 0 and the simple eigenvalue 1/2.

**Reading choices.** The algebraic multiplicity of μ is the dimension of the space of generalized
eigenvectors, the union of the kernels of the powers of A - μ. The list β consists of the positive
eigenvalues of the self-adjoint part, each as often as the dimension of its eigenspace, in
decreasing order, followed by zeros if there are only finitely many. This is the meaning of
the i-th largest eigenvalue on an infinite-dimensional space, where a compact operator has 0 in
its spectrum and the negative eigenvalues come after infinitely many others, so a decreasing list
never reaches them. On a finite-dimensional space part 2 is true as well, and there the matrix
theorem quoted above, which also counts negative eigenvalues, says more.

**What changed.** The former edition states only that the trace of (A + A*)/2 and the trace of A
have the same real part, for matrices. It has no compact operator, no eigenvalue and no partial
sum.

**Earlier work.** The mathematics is not new. The matrix inequality is Ky Fan's (Proc. Nat.
Acad. Sci. 36 (1950), 31-35), quoted by the asker from Horn and Johnson. That a compact operator
need not have eigenvalues, with the Volterra operator as the example, is a comment by Christian
Remling on the question. A full written proof for compact operators was posted by
@PythonProgrammer77 on 2026-12-27 in a comment on review issue 190577 of this repository, with
files in research/mo-301063 of github.com/PythonProgrammer77/open-math-agents (commit
688bc37b07f2, "Partial sums for compact operators and a trace defect"): every finite k, what
becomes of the equality case, and a Volterra example in which the total sums differ; the Lean file
that goes with it, CompactSums.lean, checks only the last finite inequality. This problem was
chosen, and the triangular basis, the eigenvalue list, Ky Fan's bound and the finite case were
written, before we knew of that answer; the Volterra part was written in Lean after we learned
that the answer existed, without reading it. The proof follows the classical route for matrices:
a triangular (Schur) basis for the chosen eigenvalues and Ky Fan's maximum principle for sums of
eigenvalues of a self-adjoint operator. What is claimed here is the Lean proof of the whole
statement; the result itself, for compact operators, was published first in his answer.
-/

open MeasureTheory

namespace OMA.S_mo_301063_c2

/-- The self-adjoint part (A + A*)/2. -/
noncomputable def selfAdjointPart {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (A : H →L[ℂ] H) : H →L[ℂ] H :=
  (1 / 2 : ℂ) • (A + ContinuousLinearMap.adjoint A)

/-- `z` is a family of eigenvalues of `A`, each value taken at most as often as its algebraic
multiplicity, the dimension of the space of generalized eigenvectors. (A number that is not an
eigenvalue has multiplicity 0, so it is not taken at all.) -/
def IsEigenvalueFamily {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A : H →L[ℂ] H) {ι : Type*} (z : ι → ℂ) : Prop :=
  ∀ μ : ℂ, {i | z i = μ}.encard ≤
    Cardinal.toENat (Module.rank ℂ (Module.End.maxGenEigenspace (A : H →ₗ[ℂ] H) μ))

/-- `β` lists the positive eigenvalues of `B` in decreasing order, each as often as the dimension
of its eigenspace, followed by zeros if there are only finitely many. -/
def IsEigenvalueList {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (B : H →L[ℂ] H) (β : ℕ → ℝ) : Prop :=
  Antitone β ∧ (∀ i, 0 ≤ β i) ∧ ∀ μ : ℝ, 0 < μ →
    {i | β i = μ}.encard =
      Cardinal.toENat (Module.rank ℂ (Module.End.eigenspace (B : H →ₗ[ℂ] H) (μ : ℂ)))

/-- The Hilbert space L²[0,1]. -/
abbrev L2 : Type := Lp ℂ 2 (volume.restrict (Set.Icc (0 : ℝ) 1))

universe u

theorem main :
    (∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (A : H →L[ℂ] H), IsCompactOperator A →
        (∃! β : ℕ → ℝ, IsEigenvalueList (selfAdjointPart A) β) ∧
        ∀ β : ℕ → ℝ, IsEigenvalueList (selfAdjointPart A) β →
          (∀ (k : ℕ) (z : Fin k → ℂ), IsEigenvalueFamily A z →
            ∑ i, (z i).re ≤ ∑ i ∈ Finset.range k, β i) ∧
          (∀ (ι : Type) (z : ι → ℂ), IsEigenvalueFamily A z →
            ∑' i, ENNReal.ofReal (z i).re ≤ ∑' i, ENNReal.ofReal (β i))) ∧
    (∃ V : L2 →L[ℂ] L2, IsCompactOperator V ∧
      (∀ f : L2, V f =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)] fun x => ∫ t in (0 : ℝ)..x, f t) ∧
      (∀ μ : ℂ, μ ≠ 0 → ¬ Module.End.HasEigenvalue (V : L2 →ₗ[ℂ] L2) μ) ∧
      (∀ μ : ℂ, Module.End.HasEigenvalue (selfAdjointPart V : L2 →ₗ[ℂ] L2) μ ↔
        μ = 0 ∨ μ = 1 / 2) ∧
      IsEigenvalueList (selfAdjointPart V) (fun i => if i = 0 then 1 / 2 else 0)) := by
  sorry

end OMA.S_mo_301063_c2
