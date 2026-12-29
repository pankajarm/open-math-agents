-- corrects: oeis-a377117
import Mathlib.Data.Nat.Nth
import Mathlib.Data.ZMod.Basic
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
# OEIS A377117, the divisibility and index-gap conjecture

Source: https://oeis.org/A377117 (Clark Kimberling; OEIS Foundation, CC BY-SA 4.0).
Credit: corrected version by @pankajarm.
Let t³ = 2 and b = t + t². Since b³ = 6b + 6, its constant coefficients
satisfy c(n+3) = 6(c(n)+c(n+1)), with c(1)=0, c(2)=4, c(3)=6.
The published list uses 1 at indices 0 and 1. The definition below preserves
those displayed terms and the stated algebraic coefficients from index 2 on.

The conjectural assertion is infinite divisibility for each prime and eventual
periodicity of the successive gaps. The entry's comment reads: Conjecture: every prime
divides a(n) for infinitely many n, and if K(p) = (k(1), k(2),...) is the maximal
subsequence of indices n such that p divides a(n), then the difference sequence of K(p)
is eventually periodic; indeed, K(p) is purely periodic for the first 6 primes, with
respective period lengths 1,5,3,17,2,13 and these periods: p = 2: (1);
p = 3: (1, 2, 8, 9, 4); p = 5: (21, 9, 10); p = 7: a block of length 17; p = 11: (9, 21);
p = 13: a block of length 13.

What changed. The former edition conjoined the general claim (`primeGaps`) with the six
printed gap lists, read as the exact gaps of this sequence (`tableCorrect`). The printed
lists do not fit: the terms are 1, 1, 4, 6, 24, 60, 180, ... and every term from a(3) on is
divisible by 6, so for p = 3 the indices are 3, 4, 5, ... and all gaps are 1, against the
printed (1, 2, 8, 9, 4), whose second gap is 2. The lists are numerical data that came out
wrong in the entry, not part of the general conjecture. This edition states the general
claim only, word for word as in the former edition (`primeGaps`), and leaves the lists
out; `reportedPeriods` and `tableCorrect` are dropped with them. The other definitions are
those of the former edition.
-/

namespace OMA.S_oeis_a377117_c2

def advance {R : Type} [CommSemiring R] (u : R × R × R) : R × R × R :=
  (u.2.1, u.2.2, 6 * (u.1 + u.2.1))

def state (R : Type) [CommSemiring R] (n : ℕ) : R × R × R :=
  advance^[n] (0, 4, 6)

def a : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | n + 2 => (state ℕ (n + 1)).1

noncomputable def gap (p i : ℕ) : ℕ :=
  Nat.nth (fun n => p ∣ a n) (i + 1) - Nat.nth (fun n => p ∣ a n) i

def primeGaps : Prop := ∀ p : ℕ, p.Prime →
    {n : ℕ | p ∣ a n}.Infinite ∧
    ∃ K L : ℕ, 0 < L ∧ ∀ i ≥ K, gap p (i + L) = gap p i

/-- Kimberling's general claim: every prime divides infinitely many terms, and the gaps
between consecutive such indices are eventually periodic. -/
theorem main : primeGaps := by
  sorry

end OMA.S_oeis_a377117_c2
