-- corrects: mo-135671
import Mathlib

/-!
# A series involving the q-Pochhammer symbol: identification and Heine transformation

Source: https://mathoverflow.net/questions/135671
Credit: @pankajarm

For 0 < q < 1 the source puts f(t,q) = ∑_{k ≥ 0} (tq)^k (q;q)_k, where (q;q)_k = ∏_{j=1}^{k} (1 - q^j),
remarks that the series converges for |tq| < 1, and asks whether f can be simplified, for example
identified with a known special function (q-hypergeometric or otherwise). A solution is a closed form,
or an identity expressing f through a named special function, or a transformation into a more
tractable series, with proof.

The theorem below states, for every real q with 0 < q < 1 and every complex t, four things.

1. The series ∑_k (tq)^k (q;q)_k converges exactly when |tq| < 1.
2. For |tq| < 1 its sum is the basic hypergeometric series ₂φ₁(q, q; 0; q, tq). This is the
   identification given in the answer on the source page. It holds term by term, so on its own it
   says little.
3. For |tq| < 1 its sum equals the series
     (q;q)_∞ ∑_{n ≥ 0} q^n / ((q;q)_n (1 - t q^{n+1})),
   which converges to it. This is what Heine's transformation of ₂φ₁ gives for these parameters. It is
   a real transformation: the new series is a sum of simple fractions in t, its terms decay like q^n
   whatever t is, and it shows the poles of f at t = q^{-(n+1)}.
4. The series in part 3 converges for every complex t that is none of the points q^{-(n+1)},
   n ≥ 0 (also outside the disc |tq| < 1, where the original series diverges by part 1).

Scope, stated honestly. The source question is open-ended (can f be simplified?). No closed form in
elementary functions is claimed here, and none is known to us. Parts 2 and 3 are an identity with a
named special function and a transformation into a more tractable series, the two kinds of answer the
problem text lists. Part 4 says that the new series still converges outside the disc |tq| < 1; the
theorem does not state that its sum there is analytic in t (it is, so it continues f, but that is
not part of this edition).

The former edition stated that the series has sum ₂φ₁(q, q; 0; q, tq) if and only if |tq| < 1. With
₂φ₁ defined as the sum of the same terms this is only the statement that the series converges
exactly for |tq| < 1, so it gave no simplification of f.

Earlier work. The identification in part 2 is the answer on the source page. Part 3 is Heine's
transformation of ₂φ₁ at a = b = q, c = 0, z = tq, followed by two short simplifications. In Lean,
that transformation is already proved in github.com/VladimirReshetnikov/ProveIt (commit 6fa4e1ad,
2026-09-01, Analysis/FabiusFunction/Lean/FabiusFunction/HeineTransformation.lean,
`Fabius.heine_transformation`, for ‖q‖ < 1, ‖b‖ < 1 and ‖z‖ < 1), and as an identity of formal power
series in Google DeepMind's library github.com/google-deepmind/formal-papers (commit 73c76b4ba558,
PaperLib/NumberTheory/QSeries/HeineTransform.lean). Those files were not compiled here. Only this
Lean statement and its Lean proof are claimed.

Conventions. (a;q)_n = ∏_{j=0}^{n-1} (1 - a q^j), so (q;q)_n = ∏_{j=1}^{n} (1 - q^j) as in the
source. (q;q)_∞ = ∏_{j ≥ 1} (1 - q^j); for 0 < q < 1 this product converges and is not zero. The
₂φ₁ series is ∑_n (a;q)_n (b;q)_n / ((c;q)_n (q;q)_n) z^n, the standard definition (Gasper and
Rahman). Sums are unconditional sums (`tsum`, `HasSum`, `Summable`); for |tq| < 1 all series here
converge absolutely, so no junk value occurs. No denominator below vanishes: (q;q)_n ≠ 0,
(0;q)_n = 1, and t q^{n+1} ≠ 1 either because |t q^{n+1}| < 1 (parts 2 and 3) or by the hypothesis
of part 4.
-/

namespace OMA.S_mo_135671_c2

/-- The q-Pochhammer symbol `(a;q)_n = ∏_{j=0}^{n-1} (1 - a q^j)`. -/
noncomputable def qPoch (a q : ℂ) (n : ℕ) : ℂ := ∏ j ∈ Finset.range n, (1 - a * q ^ j)

/-- The infinite q-Pochhammer symbol `(q;q)_∞ = ∏_{j ≥ 1} (1 - q^j)`. -/
noncomputable def qPochInf (q : ℂ) : ℂ := ∏' j : ℕ, (1 - q ^ (j + 1))

/-- The basic hypergeometric series `₂φ₁(a, b; c; q, z) = ∑_n (a;q)_n (b;q)_n / ((c;q)_n (q;q)_n) z^n`. -/
noncomputable def phi21 (a b c q z : ℂ) : ℂ :=
  ∑' n : ℕ, qPoch a q n * qPoch b q n / (qPoch c q n * qPoch q q n) * z ^ n

theorem main : ∀ q : ℝ, 0 < q → q < 1 → ∀ t : ℂ,
    (Summable (fun k : ℕ => (t * (q : ℂ)) ^ k * qPoch q q k) ↔ ‖t * (q : ℂ)‖ < 1) ∧
    (‖t * (q : ℂ)‖ < 1 →
      (∑' k : ℕ, (t * (q : ℂ)) ^ k * qPoch q q k) = phi21 q q 0 q (t * (q : ℂ)) ∧
      HasSum (fun n : ℕ => qPochInf q * (q : ℂ) ^ n / (qPoch q q n * (1 - t * (q : ℂ) ^ (n + 1))))
        (∑' k : ℕ, (t * (q : ℂ)) ^ k * qPoch q q k)) ∧
    ((∀ n : ℕ, t * (q : ℂ) ^ (n + 1) ≠ 1) →
      Summable (fun n : ℕ =>
        qPochInf q * (q : ℂ) ^ n / (qPoch q q n * (1 - t * (q : ℂ) ^ (n + 1))))) := by
  sorry

end OMA.S_mo_135671_c2
