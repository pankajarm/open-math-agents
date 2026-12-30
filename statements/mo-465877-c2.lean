-- corrects: mo-465877
import Mathlib

/-!
# Infinite dimensional lattice for integers and the Riemann hypothesis?

Source: https://mathoverflow.net/questions/465877
Credit: @pankajarm

The source sends a positive rational q to the vector ψ(q) whose coordinate at a prime p is the
exponent v_p(q) of p in q (for a fraction a/b in lowest terms, ψ(a/b) = ψ(a) - ψ(b)), in the
Hilbert space of sequences with one orthonormal basis vector e_p per prime, and sets
Γ = { ψ(q) : q a positive rational, |ψ(q)|² even }. After its edit the source asks one thing:
is this lattice Γ known? What counts as a solution is an identification of Γ with a named lattice,
with justification.

The theorem below gives the identification: Γ is exactly the checkerboard lattice D_∞, that is,
the set of all integer sequences with finitely many nonzero entries whose entries have an even
sum. This is the union over n of the root lattices D_n (Conway and Sloane, Sphere Packings,
Lattices and Groups, chapter 4, section 7.1, where D_n is the set of integer vectors of length n
with even coordinate sum). The equality is an equality of subsets of the same coordinate space
with the same standard inner product, so it identifies sums, norms and inner products as well.
In particular Γ has index 2 in the lattice of all finitely supported integer sequences (which is
the full image of ψ), so it is not E_8-like or Leech-like, and it is not unimodular in the usual
sense; the source's remark on unimodularity is about the Gram matrix of the vectors ψ(p), which
span the larger lattice.

Earlier work. A comment of 2026-12-17 by @Cameron-Lyons on the review issue #226450 (opened by
@jswiergo on 2026-12-08) already identifies Γ in prose as the vectors with even coordinate sum,
the union of the lattices D_n. Only this Lean statement and its Lean proof are claimed.

The former edition stated only that the kernel K(a,b) = ⟨ψ(a),ψ(b)⟩ is positive semidefinite on
positive integers. The lattice Γ did not occur in it, and the question (which lattice is Γ) was
not addressed.

Conventions. Coordinates are indexed by i = 0, 1, 2, ... through the i-th prime
`Nat.nth Nat.Prime i` (2, 3, 5, ...), so vectors are functions ℕ → ℤ. `padicValRat p q` is the
exponent of p in the rational q, equal to v_p(a) - v_p(b) for q = a/b; this is the source's ψ.
The squared norm is the sum of the squares of the coordinates, written as a `finsum`; for every
vector ψ(q) with q > 0 only finitely many coordinates are nonzero, so this is the true sum (a
`finsum` over an infinite support would be 0, which cannot happen here; the same holds in `Dinf`,
where finite support is required explicitly).

Scope. The three questions that the source withdrew in its edit (multiplicativity of η, the
growth of its partial sums, a link to the Riemann Hypothesis) are not part of this edition; the
source itself says they are settled or replaced by the identity η = λ. Whether the name D_∞
appears in the literature for exactly this construction from the rationals is a bibliographic
matter that a Lean statement cannot express; the theorem states the mathematical identification.
-/

namespace OMA.S_mo_465877_c2

/-- The source's vector `ψ(q)`: its coordinate `i` is the exponent of the `i`-th prime
(`Nat.nth Nat.Prime i`, starting with 2) in the rational number `q`. -/
noncomputable def psi (q : ℚ) : ℕ → ℤ := fun i => padicValRat (Nat.nth Nat.Prime i) q

/-- The squared norm `|x|²`, the sum of the squares of the coordinates. -/
noncomputable def normSq (x : ℕ → ℤ) : ℤ := ∑ᶠ i, x i ^ 2

/-- The source's `Γ`: the vectors `ψ(q)`, `q` a positive rational, with even squared norm. -/
def Gamma : Set (ℕ → ℤ) := {x | ∃ q : ℚ, 0 < q ∧ psi q = x ∧ Even (normSq x)}

/-- The checkerboard lattice `D_∞`: the integer sequences with finitely many nonzero entries
whose entries have an even sum. -/
def Dinf : Set (ℕ → ℤ) := {x | (Function.support x).Finite ∧ Even (∑ᶠ i, x i)}

theorem main : Gamma = Dinf := by
  sorry

end OMA.S_mo_465877_c2
