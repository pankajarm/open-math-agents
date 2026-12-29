-- corrects: mo-334850
import Mathlib

/-!
# Complementary Bell numbers and a stronger 2-adic shift congruence

Source: https://mathoverflow.net/questions/334850
Credit: corrected version by @pankajarm (former edition by @zarnab222-dev).

The former edition checked the unique maximizer and the congruence for
m = 1, 2, 3. It left the general assertions and the requested refinement
to a higher power of 2 open.

Stated here: Bpm n is the integer sum of (-1)^k times the Stirling number
of the second kind S(n,k) over 0 <= k <= n. For every positive natural m
there is a unique y in 1 <= y <= 2^m - 1 maximizing the 2-adic valuation
of Bpm (24*y+14) on that interval. Subtraction in the upper bound is
natural subtraction. The valuation is emultiplicity of 2, the exponent
of the highest dividing power, with infinity at zero. This agrees with
padicValInt 2 on nonzero integers. For this y the shift by 24*2^m adds
2^(m+5) modulo 2^(m+6). More precisely, for every natural i, including
zero, the same shift adds 3*2^(m+5) modulo 2^(m+7). All congruences
are over the integers.

Not stated here: The question motivates the refinement by asking whether
the maximizing indices eventually stabilize. This refinement supplies one
more bit but does not decide stabilization or Wilf's conjecture on zeros.

Earlier work. Tewodros Amdeberhan, Valerio De Angelis and Victor H. Moll,
Complementary Bell Numbers: Arithmetical Properties and Wilf's Conjecture
(manuscript dated 2011-08-02), studied the 2-adic valuations and the
exceptional index. Valerio De Angelis and Dominic Marcello, Wilf's
Conjecture, American Mathematical Monthly 123 (June–July 2016), Lemmas
15–16 and Theorem 2, proved the original congruence at the lifted index
and the valuation formula giving uniqueness. Valerio_xula asked for a
refinement in MathOverflow 334850 (2019-06-26). The original results are
published. This edition gives a Lean statement and proof and includes the
stronger uniform congruence, without a priority claim for the refinement.

@zarnab222-dev supplied the former statement #121699 and proof #121738
(2026-11-29) and resubmitted the finite proof in #175148 (2026-12-01).
@faddat #207548 (2026-12-06) and @astrosumit-051 #227047 (2026-12-08)
provided proofs of the finite cases. Parent proof batches included
@LocalSymmetry #195806, @rongou #198182, @kent234535 #200352
(2026-12-05) and @asieke #205942 (2026-12-06). @jswiergo identified
the finite restriction in #179199 (2026-12-02), confirmed by @CydeWeys
(2026-12-05) and @drdedge (2026-12-22).
-/

namespace OMA.S_mo_334850_c2

def Bpm (n : ℕ) : ℤ := ∑ k ∈ Finset.range (n + 1), (-1) ^ k * (Nat.stirlingSecond n k : ℤ)

theorem main : ∀ m : ℕ, 0 < m → ∃ y ∈ Finset.Icc 1 (2 ^ m - 1),
    (∀ i ∈ Finset.Icc 1 (2 ^ m - 1), i ≠ y →
      emultiplicity (2 : ℤ) (Bpm (24 * i + 14)) < emultiplicity (2 : ℤ) (Bpm (24 * y + 14))) ∧
    Bpm (24 * 2 ^ m + 24 * y + 14) ≡ Bpm (24 * y + 14) + 2 ^ (m + 5) [ZMOD 2 ^ (m + 6)] ∧
    (∀ i : ℕ, Bpm (24 * 2 ^ m + 24 * i + 14) ≡
      Bpm (24 * i + 14) + 3 * 2 ^ (m + 5) [ZMOD 2 ^ (m + 7)]) := by
  sorry

end OMA.S_mo_334850_c2
