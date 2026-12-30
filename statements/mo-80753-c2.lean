-- corrects: mo-80753
import Mathlib

/-!
# Automorphisms of local fields: finite extensions of the p-adic numbers

Source: https://mathoverflow.net/questions/80753
Credit: @pankajarm

The post recalls that the real numbers and the p-adic numbers have no field automorphism other
than the identity, even when the topology is ignored (for the p-adic numbers by Wagner,
Automorphisms of p-adic number fields, Amer. Math. Monthly 81 (1974), 51-52), and then asks two
things: (a) is there a conceptual explanation, and (b) what happens for finite extensions of the
p-adic numbers.

The former edition `mo-80753` states only the two facts that the post itself quotes with proofs
(every ring automorphism of the reals and of the p-adic numbers is the identity). It leaves
question (b) out.

This edition states the answer to (b). Let K be a finite extension of the p-adic numbers, given
as a field with a finite-dimensional algebra structure over them, and no topology on K.

1. Every ring homomorphism from the p-adic numbers to K is the structure map. No continuity is
   assumed. With K the p-adic numbers themselves this contains the fact quoted in the post.
2. Hence every field automorphism of K, taken as an abstract ring isomorphism, fixes the p-adic
   numbers pointwise, so it is an automorphism of K over them.
3. Hence the abstract automorphism group of K is finite, with at most [K : Q_p] elements. This is
   the contrast with the complex numbers that the post asks about: nothing dramatic happens.

Earlier work on the page: the first comment says that the argument of the post shows that all
automorphisms of a finite extension are continuous in the p-adic topology and hence the identity
on the p-adic numbers; a later comment agrees (it reads: Torsten is right about (b)), and another
notes that the argument needs only a homomorphism, not surjectivity. No proof is written out
there and the question has no answer post. The proof given with this edition follows that route:
p-adic integers are sent into the unit ball of K because 1 + p x^l is an l-th power for every
prime l other than p, and the value group of K is discrete.

In Lean, the TauCeti library (github.com/TauCetiProject/TauCeti, commit a0668ff6f902, 2026-12-25,
TauCeti/NumberTheory/LocalField/RingHom/Padic.lean) proves
`subsingleton_ringHom_padic_of_finiteDimensional` (there is only one ring homomorphism from the
p-adic numbers to a finite-dimensional extension, with no topology assumed) and
`RingEquiv.toPadicAlgEquiv`; part 1 follows from the first, part 2 by composition, and part 3 from
a bound in Mathlib. That file was not compiled here. Only this Lean statement and its Lean proof
are claimed.

Not stated here: question (a), which asks for an explanation and has no formal content, and the
remark that the group in 3 can be nontrivial (for instance for a quadratic extension).
-/

namespace OMA.S_mo_80753_c2

theorem main : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Algebra ℚ_[p] K]
    [FiniteDimensional ℚ_[p] K],
    (∀ τ : ℚ_[p] →+* K, ∀ x : ℚ_[p], τ x = algebraMap ℚ_[p] K x) ∧
    (∀ σ : K ≃+* K, ∀ x : ℚ_[p], σ (algebraMap ℚ_[p] K x) = algebraMap ℚ_[p] K x) ∧
    Finite (K ≃+* K) ∧
    Nat.card (K ≃+* K) ≤ Module.finrank ℚ_[p] K := by
  sorry

end OMA.S_mo_80753_c2
