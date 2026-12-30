-- corrects: oeis-a326390
import Mathlib

/-!
# A326390: neighbouring pairs kept at a second seating, with the garbled quartic set right

The live OEIS entry A326390 (read 2026-12-29, revision 52 of Aug 06 2019) says:
T(n,k) is the number of ways of seating n people around a table for the second time so
that k pairs are maintained. Sum of each row is equal to n!. Weighted average of each row
using k as weights converges to 2 for large n and is given with following formula:
(Sum_{k} T(n,k)*k)/n! = 2/(n-1) + 2 (conjectured). Formulas:
T(n,n-2) = n^2*(n-3) for n > 3 (conjectured);
T(n,n-3) = (3/4)*n^4 + 6*n^3 + (2/3)*n^2 - 14*n + 6 for n > 4 (conjectured).
Rotations and reflections count as different seatings (the entry's example for T(5,3)).

What changed against the first edition oeis-a326390. That edition joined the three
conjectures by `and`, with the quartic transcribed as printed, and it was refuted through
the quartic alone: at n = 5 the printed polynomial is 14057/12, not an integer. The two
real conjectures were left untouched. The printed quartic is garbled (at n = 6 it gives
2214 where the table has 240). This edition keeps the definitions of the first edition
word for word and states

* the row mean 2/(n-1) + 2 for every n >= 3 and its limit 2, as before;
* T(n,n-2) = n^2 (n-3) for every n > 3, as before;
* that the quartic as printed does not hold for all n > 4. It is stated as false, not
  dropped and not replaced.

Not stated: a repaired quartic. The entry's b-file (rows 0 to 17) fits
T(n,n-3) = (2/3) n^2 (n-4) (2n-7) for every n from 5 to 17. That is an observation from the
data made for this edition; it is not proved here and is not part of the theorem. The
entry's higher formulas for T(n,n-4), T(n,n-5), T(n,n-6) are not treated; the site's
problem text asks about the three formulas above only.

Earlier work. The first edition was formalized by KoaOkano (upstream pull request 12305,
merged 2026-11-27) and refuted by KoaOkano (upstream pull request 14917, merged 2026-11-28)
through the non-integer value of the printed quartic at n = 5; the third part of this
edition is that observation. That refutation was shortened by wonsukchoi (pull request
37292, merged 2026-11-28) and by hafidh561 (pull request 40773, closed unmerged). A search
of upstream pull requests and issues for the entry number on 2026-12-29 found these four
and nothing else: no proof of the mean formula or of T(n,n-2), and the OEIS entry lists
both as conjectured.

Source: https://oeis.org/A326390
Credit: corrected version by @pankajarm (former edition by @KoaOkano).
-/

namespace OMA.S_oeis_a326390_c2
open Filter Topology

def kept {n : ℕ} (p : Equiv.Perm (Fin n)) : ℕ :=
  (Finset.univ.filter (fun i => p (finRotate n i) = finRotate n (p i) ∨
    p i = finRotate n (p (finRotate n i)))).card

def entry (n k : ℕ) : ℕ :=
  (Finset.univ.filter (fun p : Equiv.Perm (Fin n) => kept p = k)).card

noncomputable def mean (n : ℕ) : ℝ :=
  (∑ k ∈ Finset.range (n+1), (k:ℝ)*entry n k)/(n.factorial:ℝ)

/-- The row mean and its limit, the entry next to the diagonal pair, and the failure of the
quartic as printed. A seat `i` keeps its pair when the people at seats `i` and `i+1` were
neighbours before, in either order. -/
theorem main :
    ((∀ n : ℕ, 3 ≤ n → mean n = 2/((n:ℝ)-1)+2) ∧ Tendsto mean atTop (𝓝 2)) ∧
    (∀ n : ℕ, 3 < n → entry n (n-2) = n^2*(n-3)) ∧
    ¬ (∀ n : ℕ, 4 < n → (entry n (n-3):ℚ) =
      3/4*(n:ℚ)^4 + 6*(n:ℚ)^3 + 2/3*(n:ℚ)^2 - 14*(n:ℚ) + 6) := by
  sorry

end OMA.S_oeis_a326390_c2
