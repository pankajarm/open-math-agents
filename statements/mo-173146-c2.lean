-- corrects: mo-173146
import Mathlib

/-!
Source: https://mathoverflow.net/questions/173146
Credit: corrected version by @pankajarm (former edition by @faddat).

The former edition proved that a continuous bijection from a compact space to a
Hausdorff space is a homeomorphism. It omitted the choice of clopen partitions
and maps for the countable spaces in MateAndres's question.

Stated here: stage zero is the whole space, successor stages take the relative
derived set and limit stages take intersections. Last X a means that the rank
in Milliet's convention is a + 1. For Hausdorff spaces at this rank the degree
is the cardinality of stage a. Every nonempty countable compact Hausdorff space
has a last stage and that stage is finite. Given any matching s of the two last
stages, the homeomorphism extends s. The construction partitions both spaces
into corresponding clopen neighborhoods of their last-stage points. Inside
each pair, the punctured neighborhoods are matched by disjoint clopen pieces.
For arbitrary surjective enumerations u and v, the request u n is covered by step 2*n and
v n by step 2*n+1 whenever the point belongs to the punctured neighborhood.
Empty pieces are allowed for requests already met. Each nonempty pair has a
common lower last stage with one point on each side. The local maps agree with
the global homeomorphism. Surjective enumerations exist by countability.

The locally compact assertion in the quoted proof fails. The one-point
compactification of the discrete naturals and its disjoint union with another
copy of the naturals both have rank two and degree one, yet only the former is
compact. The last conjunct gives this counterexample.

Not stated here: the ordinal normal form of a compact space and the paper's
correspondence results are outside the partition and map question. The
construction uses individual requests in place of grouping prechosen shells.

Earlier work. S. Mazurkiewicz and W. Sierpiński, Contribution à la topologie
des ensembles dénombrables, Fundamenta Mathematicae 1 (1920), 17–27, give the
compact classification. Cédric Milliet, A remark on Cantor derivative (2011),
arXiv:1104.0287, proof of the unnumbered Mazurkiewicz–Sierpiński theorem,
describes the alternating construction. David R. MacIver's Topology by Example
(2026, commit 568f7d05) formalizes a compatible well-order and a finite-rank
single-point case. The construction here is independent.

@vince-gonzalez #132754 and #132761 (2026-11-30) gave the parent statement and
a proof of its criterion. @Mikifrfr #184021 (2026-12-02) proposed the same
statement. The criterion also appeared in the 2026-12-02 batches @zhoubobby
#183539, @mjkang-estrella #182734, @faddat #182676, @Oceanswave #183758,
@LocalSymmetry #182882, @yongukpark #183465 and @xor2k #185626, and in
@vince-gonzalez #193702 (2026-12-04). @Interne52105110 #200009 (2026-12-05)
and @kent234535 #214091 (2026-12-06) also proved the criterion. @faddat
#209935 (2026-12-06) supplied the merged proof and #218268 (2026-12-07)
repeated it. @CydeWeys #195622 (2026-12-05) identified the missing content,
confirmed by @jswiergo (2026-12-05) and @vmancier (2026-12-25).
@vince-gonzalez #292578 (2026-12-14) and #316911 (2026-12-18) documented
the order of the parent submissions. The compact result is already published.
Only the Lean statement and its Lean proof are claimed here.
-/

namespace OMA.S_mo_173146_c2

open Set

def stage (X : Type) [TopologicalSpace X] (a : Ordinal) : Set X :=
  CantorBendixson.iteratedDerivedSet univ a

def Last (X : Type) [TopologicalSpace X] (a : Ordinal) : Prop :=
  (stage X a).Nonempty ∧ stage X (a + 1) = ∅

def Pieces {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (a : Ordinal) (p : X) (q : Y) (U : Set X) (V : Set Y)
    (u : ℕ → X) (v : ℕ → Y) (f : X → Y) : Prop :=
  ∃ A : ℕ → Set X, ∃ B : ℕ → Set Y,
    (∀ n, IsClopen (A n) ∧ IsClopen (B n)) ∧
    (∀ n, A n ⊆ U \ {p} ∧ B n ⊆ V \ {q}) ∧
    (∀ i j, i < j → Disjoint (A i) (A j) ∧ Disjoint (B i) (B j)) ∧
    (∀ n, u n ∈ U \ {p} → ∃ k ≤ 2 * n, u n ∈ A k) ∧
    (∀ n, v n ∈ V \ {q} → ∃ k ≤ 2 * n + 1, v n ∈ B k) ∧
    (∀ n, ∃ g : A n ≃ₜ B n, ∀ x : A n, (g x : Y) = f x) ∧
    (∀ n, (A n).Nonempty → ∃ b < a,
      (A n ∩ stage X b).ncard = 1 ∧ (B n ∩ stage Y b).ncard = 1 ∧
      Disjoint (A n) (stage X (b + 1)) ∧ Disjoint (B n) (stage Y (b + 1)))

def Construction {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (a : Ordinal) (s : stage X a ≃ stage Y a)
    (u : ℕ → X) (v : ℕ → Y) (e : X ≃ₜ Y) : Prop :=
  (∀ p : stage X a, e p = s p) ∧
  ∃ U : stage X a → Set X, ∃ V : stage X a → Set Y,
    (∀ p, IsClopen (U p) ∧ IsClopen (V p) ∧
      U p ∩ stage X a = {p.val} ∧ V p ∩ stage Y a = {(s p).val}) ∧
    (∀ p r, p ≠ r → Disjoint (U p) (U r) ∧ Disjoint (V p) (V r)) ∧
    (⋃ p, U p) = univ ∧ (⋃ p, V p) = univ ∧
    ∀ p, e '' U p = V p ∧ Pieces a p.val (s p).val (U p) (V p) u v e

theorem main :
    (∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [Countable X],
      IsEmpty X ∨ ∃ a : Ordinal, Last X a ∧ (stage X a).Finite) ∧
    (∀ (X Y : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [Countable X]
      [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [Countable Y]
      (a : Ordinal), Last X a → Last Y a →
      ∀ (s : stage X a ≃ stage Y a) (u : ℕ → X) (v : ℕ → Y),
        Function.Surjective u → Function.Surjective v →
        ∃ e : X ≃ₜ Y, Construction a s u v e) ∧
    (Last (OnePoint ℕ) 1 ∧ Last (OnePoint ℕ ⊕ ℕ) 1 ∧
      (stage (OnePoint ℕ) 1).ncard = 1 ∧ (stage (OnePoint ℕ ⊕ ℕ) 1).ncard = 1 ∧
      ¬ Nonempty (OnePoint ℕ ≃ₜ (OnePoint ℕ ⊕ ℕ))) := by
  sorry

end OMA.S_mo_173146_c2

