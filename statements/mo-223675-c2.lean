-- corrects: mo-223675
import Mathlib

/-!
# When a central involution splits off over a symmetric group: exactly n = 3 and n ≥ 7

Source: https://mathoverflow.net/questions/223675
Credit: corrected version by @pankajarm (former edition by @koolkao).

The entry. Maryam (MathOverflow 223675, 2015-11-15) asks: let G be a finite group and t an
involution in G such that C_G(t)/⟨t⟩ is isomorphic to S_(n-2) and C_G(t) contains some subgroup
isomorphic to S_(n-3). Is it true that ⟨t⟩ has a complement in C_G(t), that is, a subgroup L
with L ∩ ⟨t⟩ = 1 and C_G(t) = L⟨t⟩? The site counts as a solution a proof that a complement
always exists, or a counterexample (G, t, n).

What is stated. The answer for every n for which the question makes sense (n ≥ 3, so that
S_(n-3) exists): the implication holds for all finite groups G and all involutions t if and
only if n = 3 or n ≥ 7. So a complement always exists for n = 3 and for every n ≥ 7, and for
each of n = 4, 5, 6 there is a counterexample.

Reading choices. As in the former edition: S_k is Equiv.Perm (Fin k); an involution is an
element of order 2; C_G(t) is Subgroup.centralizer {t}; C_G(t)/⟨t⟩ ≅ S_(n-2) is stated as a
surjective homomorphism from C_G(t) to S_(n-2) with kernel ⟨t⟩; the copy of S_(n-3) is a
subgroup H ≤ C_G(t) with an isomorphism to S_(n-3), and as in the question nothing is assumed
about its position relative to ⟨t⟩, so H may contain t. This literal reading matters for n = 5
only: the counterexample there has H = ⟨t⟩ as the copy of S_2, and if H were required to avoid t
the claim would hold for n = 5. For n = 3 and n = 4 the group H is trivial, and for n ≥ 6 it
cannot contain the central element t, because S_(n-3) then has trivial centre. A complement is
a subgroup L ≤ C_G(t) with L ⊓ ⟨t⟩ = ⊥ and L ⊔ ⟨t⟩ = C_G(t), and the join is the product L⟨t⟩
because t is central in C_G(t). SplitsAt n names the claim of the question for one n.

What changed. The former edition states only that the claim is not true for all n ≥ 3. The
site's review flagged it, because its merged proof uses n = 4 with G cyclic of order 4, where
the hypothesis on S_(n-3) is empty, and says nothing about the substantive range. Here the
claim is decided for every n.

Earlier work. The mathematics is known from the page. Derek Holt's answer (2015-11-15) gives
the positive result for n - 2 ≥ 5 by citing that the restriction of the second cohomology
with coefficients in the field of two elements from S_m to S_(m-1) is an isomorphism for
m ≥ 5 (Schur's presentations of the covering groups; Huppert, Endliche Gruppen I). Geoff
Robinson's answer gives another argument for odd n ≥ 7 by a theorem of Gaschütz. Marty Isaacs
gives the counterexample GL(2,3) for n = 6 in a comment. In Lean, the merged proof by @nijv (pull
request 87188) treats n = 4 with the cyclic group of order 4, and the unmerged pull request
92713 by @rodolfoquint treats n = 6 with GL(2,3). Review issue 121954 (@jswiergo) reports the
defect. Claimed here is the statement for all n and its Lean proof, in particular the case
n ≥ 7, which is proved directly from conjugation of lifted transpositions, without
cohomology.
-/

namespace OMA.S_mo_223675_c2

/-- The claim of the question for one value of `n`: for every finite group `G` and involution
`t` with `C_G(t)/⟨t⟩ ≅ S_(n-2)` and a copy of `S_(n-3)` in `C_G(t)`, the subgroup `⟨t⟩` has a
complement in `C_G(t)`. -/
def SplitsAt (n : ℕ) : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (t : G), orderOf t = 2 →
    (∃ φ : Subgroup.centralizer {t} →* Equiv.Perm (Fin (n - 2)), Function.Surjective φ ∧
      φ.ker = (Subgroup.zpowers t).subgroupOf (Subgroup.centralizer {t})) →
    (∃ H : Subgroup G, H ≤ Subgroup.centralizer {t} ∧ Nonempty (H ≃* Equiv.Perm (Fin (n - 3)))) →
    ∃ L : Subgroup G, L ≤ Subgroup.centralizer {t} ∧ L ⊓ Subgroup.zpowers t = ⊥ ∧
      L ⊔ Subgroup.zpowers t = Subgroup.centralizer {t}

theorem main : ∀ n : ℕ, 3 ≤ n → (SplitsAt n ↔ n = 3 ∨ 7 ≤ n) := by
  sorry

end OMA.S_mo_223675_c2
