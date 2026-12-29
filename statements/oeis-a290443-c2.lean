-- corrects: oeis-a290443
import Mathlib.Combinatorics.Enumerative.Catalan.Basic
import Mathlib.Data.Rat.Defs

/-!
# A290443: a recurrence for products of Catalan and Motzkin numbers, with the doubled sign corrected

Sources: https://oeis.org/A290443 (conjecture by R. J. Mathar, Aug 05 2017) and
https://oeis.org/A001006.
Credit: corrected version by @pankajarm.

Entry (N. J. A. Sloane), offset 1: a(n) = Catalan(n)*Motzkin(n-1); data 1, 2, 10, 56, 378, ...
Formula section:
Conjecture: n*(n+1)^2*a(n) -2*-n*(2*n-1)^2*a(n-1) -12*(n-2)*(2*n-1)*(2*n-3)*a(n-2)=0.
- R. J. Mathar, Aug 05 2017
The Motzkin numbers are specified over the rationals by their standard recurrence and initial
values, as in OEIS A001006.

What changed. The former edition kept the middle term as printed, with the factor `-2*-n`, that
is, +2*n*(2*n-1)^2*a(n-1). With that sign the recurrence fails on the first data terms: at n = 3
it gives 3*16*10 + 2*3*25*2 - 12*1*5*3*1 = 480 + 300 - 180, not 0, and the former edition was
refuted there. The doubled sign is a misprint for `-2*n`: with -2*n*(2*n-1)^2*a(n-1) the same
line gives 480 - 300 - 180 = 0. This edition states the recurrence with the middle term
-2*n*(2*n-1)^2*a(n-1), for every n >= 2: at n = 2 the factor (n-2) removes the a(n-2) term and
the line reads 2*9*2 - 2*2*9*1 = 0. The former edition started at n = 3. The definitions are
unchanged.
-/

namespace OMA.S_oeis_a290443_c2

/-- The Motzkin numbers, with the offset and recurrence of A001006. -/
def motzkin : ℕ → ℚ
  | 0 => 1
  | 1 => 1
  | k+2 => ((2*(k : ℚ)+5) * motzkin (k+1) + 3*((k : ℚ)+1) * motzkin k) / (k+4 : ℚ)

/-- Sequence A290443, used at indices `n ≥ 1`. -/
def a (n : ℕ) : ℚ := (catalan n : ℚ) * motzkin (n-1)

theorem main : ∀ n : ℕ, 2 ≤ n →
    (n : ℚ)*((n : ℚ)+1)^2*a n - 2*(n : ℚ)*(2*(n : ℚ)-1)^2*a (n-1)
      - 12*((n : ℚ)-2)*(2*(n : ℚ)-1)*(2*(n : ℚ)-3)*a (n-2) = 0 := by
  sorry

end OMA.S_oeis_a290443_c2
