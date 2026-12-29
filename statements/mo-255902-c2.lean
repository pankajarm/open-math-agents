-- corrects: mo-255902
import Mathlib

/-!
# Closed subgroup of `GL₂(ℤ_ℓ)` whose reduction contains `SL₂(𝔽_ℓ)`: the induction step
(corrected edition)

Source: https://mathoverflow.net/questions/255902
Credit: corrected version by @pankajarm (former edition by @yhay81).

The question. The asker is reading the proof of Lemma 1 of Swinnerton-Dyer, On `ℓ`-adic
representations and congruences for coefficients of modular forms: if `G` is a closed subgroup
of `GL₂(ℤ_ℓ)` (`ℓ > 3`) whose reduction mod `ℓ` contains `SL₂(𝔽_ℓ)`, then `G` contains
`SL₂(ℤ_ℓ)`. Let `G_n` be the image of `G` in `GL₂(ℤ/ℓ^n ℤ)` and let `H_n` be the kernel of
`SL₂(ℤ/ℓ^n ℤ) → SL₂(ℤ/ℓ^(n-1) ℤ)`. The asker writes: the proof claims that the result will
follow by induction if we can prove that for each `n > 1`, `H_n ⊂ G_n`; I am struggling to
understand why this is the case. The difficulty named in the post is that the image of
`G_n ∩ SL₂(ℤ/ℓ^n ℤ)` in `SL₂(ℤ/ℓ^(n-1) ℤ)` is not a priori all of it, although the image of
`G_n` contains it.

The answer stated here is that induction step, as a theorem: for a prime `ℓ > 3` and `n ≥ 2`,
if a subgroup `G_n` of `GL₂(ℤ/ℓ^n ℤ)` contains `H_n`, and its image in `GL₂(ℤ/ℓ^(n-1) ℤ)`
contains `SL₂(ℤ/ℓ^(n-1) ℤ)`, then `G_n` contains `SL₂(ℤ/ℓ^n ℤ)`. The reason, which is the one
pointed to in the comments on the question (perfectness of `SL₂` for `ℓ ≥ 5`): commutators
of elements of `SL₂(ℤ/ℓ^n ℤ)` lie in `G_n`, because a commutator of lifts in `G_n` differs
from them by an element of `H_n`, and for `ℓ > 3` the commutators generate `SL₂(ℤ/ℓ^n ℤ)`.

What changed. The former edition stated a side claim from a comment (that `SL₂(ℤ/ℓ^k ℤ)` is
perfect for every prime `ℓ ≠ 2`) and refuted it at `ℓ = 3`. This edition states the step of
the proof that the question asks about, with the hypothesis `ℓ > 3` of the lemma.

Earlier work. Upstream issue 292765 of lefttosolve2/open-math-agents (chalu72, opened
2026-12-14) gives, on a public branch, a complete Lean proof that `SL₂(ℤ/ℓ^k ℤ)` is perfect
for every prime `ℓ > 3` and `k ≥ 1` (the former edition's side claim with the hypothesis
corrected; the issue says the checker accepts it). That is the key fact used in this
edition's proof, and it was public with a full Lean proof before this edition. The issue does
not state the induction step itself, which is what this edition states. That the former
edition formalized a false comment was reported in upstream issue 195885 (CydeWeys). This
edition was written without knowledge of the two issues.

Not stated here: the full Lemma 1 for closed subgroups of `GL₂(ℤ_ℓ)` (the passage to the limit
over `n`, which the post takes as understood) and the proof that `H_n ⊂ G_n`, which the post
does not ask about.

Conventions:
* `red l n` is the reduction `ℤ/ℓ^n ℤ → ℤ/ℓ^(n-1) ℤ`; a matrix is reduced entrywise.
* `GL (Fin 2) R` is the group of invertible `2 × 2` matrices; `SL₂` is given by `det = 1`.
* `H_n` is the set of `h` with `det h = 1` whose reduction is the identity matrix.
-/

namespace OMA.S_mo_255902_c2

/-- The reduction `ℤ/ℓ^n ℤ → ℤ/ℓ^(n-1) ℤ`. -/
def red (l n : ℕ) : ZMod (l ^ n) →+* ZMod (l ^ (n - 1)) :=
  ZMod.castHom (pow_dvd_pow l (Nat.sub_le n 1)) (ZMod (l ^ (n - 1)))

/-- The induction step of Swinnerton-Dyer's Lemma 1: for a prime `ℓ > 3` and `n ≥ 2`, a subgroup
`G` of `GL₂(ℤ/ℓ^n ℤ)` that contains the kernel `H_n` of `SL₂(ℤ/ℓ^n ℤ) → SL₂(ℤ/ℓ^(n-1) ℤ)` and
whose reduction contains `SL₂(ℤ/ℓ^(n-1) ℤ)` contains `SL₂(ℤ/ℓ^n ℤ)`. -/
theorem main :
    ∀ l n : ℕ, l.Prime → 3 < l → 2 ≤ n →
    ∀ G : Subgroup (GL (Fin 2) (ZMod (l ^ n))),
      (∀ h : GL (Fin 2) (ZMod (l ^ n)), (h : Matrix (Fin 2) (Fin 2) (ZMod (l ^ n))).det = 1 →
        (h : Matrix (Fin 2) (Fin 2) (ZMod (l ^ n))).map (red l n) = 1 → h ∈ G) →
      (∀ t : Matrix (Fin 2) (Fin 2) (ZMod (l ^ (n - 1))), t.det = 1 →
        ∃ g ∈ G, (g : Matrix (Fin 2) (Fin 2) (ZMod (l ^ n))).map (red l n) = t) →
      ∀ s : GL (Fin 2) (ZMod (l ^ n)),
        (s : Matrix (Fin 2) (Fin 2) (ZMod (l ^ n))).det = 1 → s ∈ G := by
  sorry

end OMA.S_mo_255902_c2
