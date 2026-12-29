-- corrects: oeis-a059837
import Mathlib.Data.Nat.Choose.Basic

/-!
# Mathar's recurrence for A059837, the diagonal of A059836, with the terms numbered from 0

Source: https://oeis.org/A059837 (R. J. Mathar's conjecture)
Credit: corrected version by @pankajarm.

Entry A059837 (N. J. A. Sloane, Feb 25 2001), offset 1: Diagonal T(s,s) of triangle A059836.
Data: 1, 1, 4, 18, 144, 1200, 14400, 176400, 2822400, ...
Formula lines of the entry: a(n) = (n-1)!*binomial(n-1,floor(n-1,2)), n >= 1.
Conjecture: (n+1)*a(n) - 2*n*a(n-1) - 4*n*(n-1)^2*a(n-2) = 0. - R. J. Mathar, Nov 24 2012.

Modeling notes:
* The entry gives a(j+1) as j! times the central binomial coefficient in row j. This is
  recorded below as diagonal j, so diagonal 0, 1, 2, 3, ... = 1, 1, 4, 18, ... are the terms
  of the entry numbered from 0.

What changed. The former edition read the recurrence with the entry's offset 1 (it set
n = t + 3, with a(n) = diagonal (t+2)), and in that reading it is false at every index: at
n = 3 the left side is 4*4 - 6*1 - 48*1 = -38. The recurrence holds when the terms are numbered
from 0, that is for b(n) = a(n+1) = diagonal n:
  (n+1)*b(n) - 2*n*b(n-1) - 4*n*(n-1)^2*b(n-2) = 0 for every n >= 2
(at n = 2: 3*4 - 4*1 - 8*1 = 0). This edition states it in that form, by setting n = t + 2
with the same three terms diagonal (t+2), diagonal (t+1), diagonal t. The definition of
diagonal is unchanged.
-/

namespace OMA.S_oeis_a059837_c2

def diagonal (j : ℕ) : ℤ := (j.factorial : ℤ)*(j.choose (j/2) : ℤ)

theorem main : ∀ t : ℕ, let n : ℤ := (t : ℤ)+2;
    (n+1)*diagonal (t+2) - 2*n*diagonal (t+1) - 4*n*(n-1)^2*diagonal t = 0 := by
  sorry

end OMA.S_oeis_a059837_c2
