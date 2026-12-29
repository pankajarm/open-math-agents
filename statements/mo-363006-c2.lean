-- corrects: mo-363006
import Mathlib

/-!
# Moment map of an O(n)-action on complex Euclidean space: no action has `μ⁻¹(0) = {0}`

Source: https://mathoverflow.net/questions/363006
Credit: @pankajarm

The question (2020-06-14): "Let (ℂ^n, ω_0) be the complex Euclidean space of dimension n with the
standard Kähler structure ω_0. I am looking for a Hamiltonian O(n)-action on (ℂ^n, ω_0) such that the
preimage μ^{-1}(0) of 0 ∈ o(n)^* under its moment map μ : ℂ^n → o(n)^* consists of the unique point
0 ∈ ℂ^n." In the comments the asker confirms that μ is meant to be Ad^*-equivariant. The site's problem
text asks for "an explicit action with its moment map and a proof that μ vanishes only at the origin,
or a proof that no such action exists".

Answer stated here: for every n ≥ 1 there is no such action.

Earlier edition. The merged statement mo-363006 claims that such an action exists for every n > 0. It
was settled by a disproof that uses n = 1 only (there o(1) = 0, so μ is identically 0), and the site
flagged it for that: the degenerate dimension says nothing about n ≥ 2. The definitions `Mat`, `V`,
`orth`, `omega` and the structure `Hamiltonian` are copied from it unchanged: a smooth action of the
orthogonal matrices on ℂ^n by maps preserving ω_0, with a smooth map μ into the skew matrices (which
stand for o(n)^* through the Frobenius pairing) that is equivariant and satisfies the moment map
equation along every smooth curve in O(n) through the identity. The structure is not empty: the
trivial action with μ = 0 is an instance. This edition states the negative answer for all n.

Earlier work. The result is due to Robert Bryant, in the comments under the question (2020-06-14):
since μ^{-1}(0) is a union of orbits the action fixes 0, the action on the tangent space at 0 is a
symplectic representation of O(n) on ℝ^{2n} without trivial summands, by a dimension count it is the
standard representation on ℂ^n, and that one does not work. The review issue 186203 of
lefttosolve2/open-math-agents (CydeWeys, 2026-12-03) points to this comment and reports that the proof
first submitted for the merged statement (pull request 171863, AndrewG179, 2026-12-01) handled n = 2
with the reflection diag(1, -1) and the intermediate value theorem; a comment there by PRabahy
(2026-12-14) adds the last step of Bryant's argument, that the moment map of the standard
representation vanishes at every nonzero real vector. Pull request 257750 (meat-daemon-404,
2026-12-11) and the proof now merged use n = 1. No Lean proof for all n was found in
the issues and pull requests of that repository on 2026-12-29. Only the Lean proof is claimed here.
Its route differs from Bryant's sketch and avoids the classification of representations: it linearizes
the finite group of diagonal sign matrices at the fixed point 0, takes a common eigenvector there, and
finds a zero of μ among the nearby points fixed by the kernel of its character. It uses only that the
action preserves ω_0 and that μ is equivariant, not the moment map equation.
-/
namespace OMA.S_mo_363006_c2
open scoped ContDiff Matrix.Norms.Elementwise
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
abbrev V (n : ℕ) := Fin n → ℂ
def orth (n : ℕ) : Set (Mat n) := {q | q.transpose * q = 1 ∧ q * q.transpose = 1}
def omega {n : ℕ} (u v : V n) : ℝ := ∑ i, ((star (u i)) * v i).im
/-- Use the invariant Frobenius pairing to represent coadjoint vectors by skew matrices.
The action is specified by its restriction to the embedded orthogonal group.
Infinitesimal generators are tested using smooth curves through the identity. -/
structure Hamiltonian (n : ℕ) where
  act : Mat n → V n → V n
  smooth_act : ContDiffOn ℝ ∞ (Function.uncurry act) (orth n ×ˢ Set.univ)
  identity_act : ∀ z, act 1 z = z
  mul_act : ∀ q ∈ orth n, ∀ r ∈ orth n, ∀ z, act (q*r) z = act q (act r z)
  symplectic : ∀ q ∈ orth n, ∀ z u v, omega (fderiv ℝ (act q) z u) (fderiv ℝ (act q) z v) = omega u v
  mu : V n → Mat n
  smooth_mu : ContDiff ℝ ∞ mu
  skew : ∀ z, (mu z).transpose = -mu z
  equivariant : ∀ q ∈ orth n, ∀ z, mu (act q z) = q * mu z * q.transpose
  moment : ∀ c : ℝ → Mat n, ContDiff ℝ ∞ c → (∀ t, c t ∈ orth n) → c 0 = 1 → ∀ z v,
    (∑ i, ∑ j, deriv c 0 i j * fderiv ℝ mu z v i j) = omega (deriv (fun t => act (c t) z) 0) v

/-- For every `n ≥ 1` no Hamiltonian `O(n)`-action on `(ℂ^n, ω_0)` has a moment map that vanishes
only at the origin. -/
theorem main : ∀ n : ℕ, 0 < n → ¬ ∃ H : Hamiltonian n, ∀ z, H.mu z = 0 ↔ z = 0 := by sorry
end OMA.S_mo_363006_c2
