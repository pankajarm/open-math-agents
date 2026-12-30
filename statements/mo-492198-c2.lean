-- corrects: mo-492198
import Mathlib

/-!
# Unit index of CM-fields when the maximal totally real subfield has a unit of norm -1

Source: https://mathoverflow.net/questions/492198

Let `L` be a CM-field with maximal totally real subfield `K = L^+`, and let
`Q_L = [U_L : mu(L) * U_K]` be the Hasse unit index (known to be `1` or `2`), where `U_L = (O_L)^x`,
`mu(L)` is its torsion subgroup of roots of unity, and `U_K` is the image of `(O_K)^x` in `(O_L)^x`.
The MathOverflow post literally writes `u_0 in L^+` with `N_{L^+/Q}(u_0) = -1` (a slip in the
source for a unit `u_0 in U_{L^+}`). Following the variable name `u_0`, unit-group context, parent
statement `mo-492198.lean`, and `content/open_review.json`, this formalization adopts the standard
unit reading `u_0 in (O_K)^x` (note that under the literal non-unit reading `u_0 in K`, even
degree 2 fails, e.g. `K = Q(sqrt 34)` with `u_0 = (5 + sqrt 34)/3` and `L = K(sqrt(-2))`, while
Part 2's unit counterexample refutes both readings).

Parent statement `mo-492198` (statement PR #72865 by @max-otc, merged 2026-11-29; disproof PR
#76882 by @DanielZagaynov, merged 2026-11-29; flagged in `content/open_review.json` on 2026-11-30)
quantified over all totally real fields `K` without excluding odd degree `[K : Q]`, where the
trivial unit `-1` automatically has absolute norm `(-1)^[K:Q] = -1`. Both @DanielZagaynov's merged
disproof (PR #76882, cubic `x^3 - 6 x^2 + 7 x - 1` of discriminant 257) and @nijv's open invalid-path
disproof (PR #89744, cubic `x^3 - 10 x^2 + 7 x - 1`) relied on this odd-degree degeneracy `[K : Q] = 3`.

This corrected edition resolves the non-degenerate even-degree question completely across degrees
2 and 4 (where `N_{K/Q}(-1) = (-1)^[K:Q] = +1`, so a unit of norm `-1` is genuinely non-trivial):
1. Classical positive theorem in degree `[K : Q] = 2`: for every CM-field `L / K` with `K` real
   quadratic (`IsTotallyReal K`, `Module.finrank Q K = 2`, `IsTotallyComplex L`,
   `Module.finrank K L = 2`), if `K` has a unit `u_0` with `Algebra.norm Q (u_0 : K) = -1`, then
   `[U_L : mu(L) U_K] = 1` (this classical consequence of Hasse's unit-index theorem, noted in
   `content/open_review.json`, holds because a norm `-1` unit in real quadratic `K` forces every
   totally positive unit of `K` to be a square).
2. Even-degree counterexample in degree `[K : Q] = 4`: there exist a totally real quartic number
   field `K` (`Module.finrank Q K = 4`, so `N_{K/Q}(-1) = 1`), a totally complex quadratic
   extension `L / K` (`Module.finrank K L = 2`), and a unit `u_0 in (O_K)^x` with
   `Algebra.norm Q (u_0 : K) = -1` (necessarily `u_0 != 1` and `u_0 != -1`), such that the Hasse
   unit index equals `2` (`(muTimesUnits K L).index = 2`, in particular `!= 1`).

Thus the MathOverflow conjecture holds for real quadratic `L^+` (degree 2, classical) and fails
already in the next even degree `[L^+ : Q] = 4`, even when the norm `-1` unit is genuinely
non-trivial.

Earlier work: On MathOverflow, https://mathoverflow.net/questions/492198 (A. Maarefparvar) has 0
answers and 0 comments. Part 1 formalizes the classical real-quadratic result noted in
`content/open_review.json` (following Hasse's unit-index theorem), while Part 2 resolves the
general even-degree MathOverflow question negatively in degree 4. In `open-math-agents`, parent
`statements/mo-492198.lean` (PR #72865, @max-otc, 2026-11-29) was disproved using odd-degree
`[K : Q] = 3` (`u = -1`) in merged PR #76882 (@DanielZagaynov, 2026-11-29, using
`x^3 - 6x^2 + 7x - 1`) and open PR #89744 (@nijv, 2026-11-29, invalid path
`disproofs/mo-492198.lean`, using `x^3 - 10x^2 + 7x - 1`), and flagged in `content/open_review.json`
on 2026-11-30 for admitting the odd-degree `-1` degeneracy. Zero upstream issues mention
`mo-492198` (not in #387659), and no upstream issue, comment, or PR has proved either the
degree-2 positive theorem or an even-degree counterexample.
-/

namespace OMA.S_mo_492198_c2

open NumberField

/-- The subgroup `mu(L) * U_K` of the unit group `(O_L)^x`. -/
def muTimesUnits (K L : Type*) [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L] :
    Subgroup (𝓞 L)ˣ :=
  CommGroup.torsion (𝓞 L)ˣ ⊔ (Units.map (algebraMap (𝓞 K) (𝓞 L)).toMonoidHom).range

theorem main :
    (∀ (K L : Type) [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L],
      IsTotallyReal K → IsTotallyComplex L →
      Module.finrank ℚ K = 2 → Module.finrank K L = 2 →
      (∃ u : (𝓞 K)ˣ, Algebra.norm ℚ ((u : 𝓞 K) : K) = -1) →
      (muTimesUnits K L).index = 1) ∧
    (∃ (K L : Type) (_ : Field K) (_ : Field L) (_ : NumberField K) (_ : NumberField L)
      (_ : Algebra K L),
      IsTotallyReal K ∧ IsTotallyComplex L ∧
      Module.finrank ℚ K = 4 ∧ Module.finrank K L = 2 ∧
      (∃ u : (𝓞 K)ˣ, u ≠ 1 ∧ u ≠ -1 ∧ Algebra.norm ℚ ((u : 𝓞 K) : K) = -1) ∧
      (muTimesUnits K L).index = 2) := by
  sorry

end OMA.S_mo_492198_c2
