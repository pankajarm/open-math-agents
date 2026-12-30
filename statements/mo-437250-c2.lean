-- corrects: mo-437250
import Mathlib

/-!
# A generalisation of the Moore-Ore criterion: relations along an infinite sequence of Frobenius powers

Source: https://mathoverflow.net/questions/437250
Credit: @pankajarm

The question (2022-12-26): K is a field of characteristic p > 0 and q = p^f. If b_1, ..., b_s in K are
not all zero and ∑ b_i w_i^(q^n) = 0 for every n, a result of Moore says that w_1, ..., w_s are linearly
dependent over F_q. "Now, assume that the algebraic closure of F_q is embedded in K and (**) holds only
for an infinite increasing sequence (n_k)_k of natural integers. My question: can one assert that the
w_i's are F_{q^r}-linearly dependent for a certain natural integer r? I checked the case s=2, and it is
true." The site's problem text counts "a proof for all s, or a counterexample" as a solution.

Answer stated here: yes, for every s and every such field K. The converse holds as well, so the theorem
is stated as a criterion: a relation with coefficients in K, not all zero, holds along some infinite
increasing sequence of Frobenius powers if and only if w_1, ..., w_s are linearly dependent over the
subfield of K with q^r elements for some r ≥ 1. The converse is easy (take the b_i in that subfield and
n_k = r k); the question asks for the direction from left to right.

Conventions. That K contains an algebraic closure of F_q is expressed by an algebra structure of K over
`AlgebraicClosure (ZMod p)`, which is an algebraic closure of F_q for every q = p^f. A subfield of K with
q^r elements is unique, being the set of roots of X^(q^r) - X, so it is F_{q^r} inside K.

Earlier edition. The merged statement mo-437250 (submitted by @Genbox) states that two relations
b₁ w₁^(q^n) + b₂ w₂^(q^n) = 0 and b₁ w₁^(q^m) + b₂ w₂^(q^m) = 0 with b₁ ≠ 0 give
w₁^(q^n) w₂^(q^m) = w₁^(q^m) w₂^(q^n), over any field. The site flagged it, since it has neither the
infinite sequence, nor general s, nor linear dependence over a finite field (see also review issue 190509
of lefttosolve2/open-math-agents, CydeWeys, 2026-12-04).

Earlier work. The theorem of Moore quoted above is the case of all n, and the asker reports the case
s = 2. The question had no answer and no comment on 2026-12-29, and no proof for general s was found in
the issues and pull requests of the repository.
PythonProgrammer77 published a written proof of the answer yes for every s on 2026-12-28 (github.com/PythonProgrammer77/open-math-agents,
commit 51a50ef4bd71, research/LTS-2026-12-27-Thousand/notes/mo-437250.md), by another route (the
intersection of the fields L^(q^n) is the algebraic closure, and the ranks of the b_i stabilize). The
answer is not new here; what is ours is the Lean proof and the converse stated with it.

Route of the proof. Suppose the w_i are linearly independent over the algebraic closure k of F_q inside K.
A minimal valuation ring of K containing k has residue field k. Subtracting k-multiples of the w_i of
largest value from the others, one finds for infinitely many n in the sequence that the value of
∑ b_i w_i^(q^n) is the value of a single term β u^(q^n) with β and u nonzero, so the sum is not zero. A
dependence over k has finitely many coefficients, and these lie in one of the subfields F_{q^r}.
-/

namespace OMA.S_mo_437250_c2

/-- For a field `K` containing an algebraic closure of `F_q`, `q = p^f`, and `w_1, ..., w_s` in `K`:
some relation `∑ b_i w_i^(q^(n_k)) = 0` with `b` in `K^s` nonzero holds along an infinite increasing
sequence `n_k` if and only if the `w_i` are linearly dependent over the subfield of `K` with `q^r`
elements for some `r ≥ 1`. -/
theorem main : ∀ (p : ℕ) [Fact p.Prime] (f : ℕ), 1 ≤ f →
    ∀ (K : Type*) [Field K] [Algebra (AlgebraicClosure (ZMod p)) K] (s : ℕ) (w : Fin s → K),
    (∃ b : Fin s → K, b ≠ 0 ∧ ∃ n : ℕ → ℕ, StrictMono n ∧
        ∀ k, ∑ i, b i * w i ^ ((p ^ f) ^ n k) = 0) ↔
      ∃ r : ℕ, 1 ≤ r ∧ ∃ F : Subfield K, Nat.card F = (p ^ f) ^ r ∧ ¬ LinearIndependent F w := by
  sorry

end OMA.S_mo_437250_c2
