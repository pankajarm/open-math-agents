-- corrects: oeis-a190036
import Mathlib

/-!
# A190036, nondecreasing sums of recent entries, with the range of the recurrence corrected

Generate the arrangements one entry at a time. The reversed prefix stores
the latest values first. Each new value lies in 0..4 and is at least the
last, and from the third entry onward it is one of the sums allowed by
the original rule. Distinct ways of writing a value give one choice.

The generating function is stated after multiplying by its denominator.
Index zero has coefficient zero because the OEIS sequence starts at one.

Source: https://oeis.org/A190036
Credit: corrected version by @pankajarm.

The entry's formula section:
  Empirical: a(n) = n^2 + 3*n - 1 for n>3.
  Conjectures from Colin Barker, May 04 2018:
  G.f.: x*(7 - 9*x + 3*x^2 + 2*x^3 - x^5) / (1 - x)^3.
  a(n) = 3*a(n-1) - 3*a(n-2) + a(n-3) for n>4.

What changed. The former edition stated the recurrence for every n > 4 (its second part, with
n = k + 5). In that range it is false at n = 6: 3*39 - 3*27 + 18 = 54, while a(6) = 53; n = 6 is
the only failure (the recurrence holds at n = 5 and for every n > 6). The printed range is a
slip: the numerator of the g.f. has degree 6 and the denominator degree 3, so the g.f. gives the
recurrence exactly for n > 6. This edition states the recurrence for n > 6 (n = k + 7). The first
part (the g.f., coefficient by coefficient) and all definitions are unchanged.
-/

namespace OMA.S_oeis_a190036_c2

def fits (x : ℕ) : List ℕ → Bool
  | [] | [_] => true
  | [a,b] => decide (x=a ∨ x=b ∨ x=a+b)
  | a::b::c::_ => decide (x=a ∨ x=b ∨ x=c ∨ x=a+b ∨ x=a+c ∨ x=b+c)

def extend : ℕ → List ℕ → ℤ
  | 0, row => if row.head? = some 4 then 1 else 0
  | m+1, row => (Finset.range 5).sum fun x =>
    if row.headD 0 ≤ x ∧ fits x row = true then extend m (x :: row) else 0

def sequence (n : ℕ) : ℤ := if n = 0 then 0 else extend (n+2) []

def lag (d n : ℕ) : ℤ := if d ≤ n then sequence (n-d) else 0
def numerator (n : ℕ) : ℤ := if n = 1 then 7 else if n = 2 then -9 else if n = 3 then 3 else if n = 4 then 2 else if n = 6 then -1 else 0

theorem main :
    (∀ n : ℕ, lag 0 n - 3*lag 1 n + 3*lag 2 n - lag 3 n = numerator n) ∧
    (∀ k : ℕ, sequence (k+7) = 3*sequence (k+6) - 3*sequence (k+5) + sequence (k+4)) := by
  sorry

end OMA.S_oeis_a190036_c2
