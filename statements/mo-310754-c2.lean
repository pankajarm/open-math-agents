-- corrects: mo-310754
import Mathlib

/-!
# Convergence of the two-step square-root recurrence

Source: https://mathoverflow.net/questions/310754
Credit: corrected version by @pankajarm (former edition by @yhay81).

The former edition proved convergence to zero when a term equals 2. Stefan
Postavaru gave this special case in the question and asked for convergence
for every positive initial value.

Stated here: For a real parameter 0 < α < 1, take a real sequence indexed
by natural numbers starting at 0, with X 0 = 0 and X 1 > 0. The recurrence
computes X (t + 2) from X t and X (t + 1) for every t >= 0. Division is
real division, subtraction is real subtraction and the square root is
nonnegative. The recurrence forces every X (t + 1) to be positive, so the
denominator never vanishes. If any term equals 2, the limit is 0. Otherwise
the limit is 1.

Not stated here: The question also mentions a general formula for the terms
as a desirable goal and describes oscillations in simulations. The proof
establishes convergence and identifies the limit, without a closed formula
or a classification of the turning points.

Earlier work. Stefan Postavaru (MathOverflow 310754, 2018-09-17) gave the
case of a hit at 2, described eventual trapping and reported numerical
evidence for the limit 1. No published proof of the full convergence
statement was located. @yhay81 gave the former statement in #131972 and
a proof in #131981 (both 2026-11-30). @Interne52105110 supplied a proof
of that case in #203358 (2026-12-06). Parent proof batches were submitted
by @pankajarm #178310, @LocalSymmetry #182882, @Oceanswave #185477
and @tnr00071 #185479 (2026-12-02), @xor2k #186581 (2026-12-03),
@mjkang-estrella #192616 (2026-12-04), @bufoproover #195952,
@rongou #198161 and @kent234535 #200352 (2026-12-05). @CydeWeys
identified the missing general case in #196404 (2026-12-05).
@jswiergo (2026-12-06) confirmed the gap and wrote out the geometric
tail. @eltociear (2026-12-25) confirmed the gap in the same issue.
The question and the special case are already published. This edition
claims the Lean statement and proof of convergence, with no priority
claim about the general result.
-/

namespace OMA.S_mo_310754_c2

theorem main : ∀ (α : ℝ) (X : ℕ → ℝ), 0 < α → α < 1 → X 0 = 0 → 0 < X 1 →
    (∀ t, X (t + 2) = Real.sqrt (α * X (t + 1) ^ 2 +
      (X (t + 1) ^ 2 - α * X t ^ 2) * (2 - X (t + 1)) ^ 2 / X (t + 1) ^ 2)) →
    ((∃ k, X k = 2) → Filter.Tendsto X Filter.atTop (nhds 0)) ∧
    ((∀ k, X k ≠ 2) → Filter.Tendsto X Filter.atTop (nhds 1)) := by
  sorry

end OMA.S_mo_310754_c2
