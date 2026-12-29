-- corrects: oeis-a333905
import Mathlib

/-!
# A333905, the lexicographically first sequence with a concatenation divisor, with the range of the recurrence corrected

The first term is indexed by one. The history is stored in reverse order.
Choose the least positive unused term that makes the last required decimal
divisibility hold. This greedy construction is the lexicographic minimum:
every finite eligible prefix can be extended. In fact, for last terms a,b one
may choose a sufficiently large decimal width d, and among a consecutive
d-digit integers above every used value one meets the residue −b*10^d mod a.

The entry (Eric Angelini, Apr 09 2020, offset 1, terms 1, 2, 3, 4, 5, 6, 10, 8,
20, 16, 40, 32, ...) has the formula lines:
  Conjectures from Colin Barker, Apr 09 2020:
  G.f.: x*(1 + 2*x + x^2 - x^4 - 2*x^5 - 4*x^7) / (1 - 2*x^2).
  a(n) = 2*a(n-2) for n>6.
  Conjecture: a(n) = 2^((n-7)/2)*(5 + 2*sqrt(2) + (2*sqrt(2) - 5)*(-1)^n) for n > 6. - Stefano Spezia, Oct 23 2021

The second conjecture is Barker's homogeneous recurrence, on the range n > 8.
Spezia's closed form is given by its equivalent two parity cases, obtained by
using (−1)^n and simplifying the half-integral powers of two.

Source: https://oeis.org/A333905
Credit: corrected version by @pankajarm.

What changed. The former edition took the range of the recurrence as printed,
n > 6. That fails at n = 8, since a(8) = 8 while 2*a(6) = 12, and the generating
function in the same lines has the term -4*x^8, so the recurrence can hold only
for n > 8. This edition states the recurrence for n > 8 (`sequence (k+9) =
2*sequence (k+7)` in place of `sequence (k+7) = 2*sequence (k+5)`). The
generating function, Spezia's closed form and all definitions are those of the
former edition.
-/

namespace OMA.S_oeis_a333905_c2

def joinDecimal (x y : ℕ) : ℕ := x * 10^(Nat.log 10 y) * 10 + y

def eligible (h : List ℕ) (y : ℕ) : Bool :=
  decide (0 < y) && !(h.contains y) &&
    match h with
    | b::a::_ => decide (a ∣ joinDecimal b y)
    | _ => true

noncomputable def leastNext (h : List ℕ) : ℕ := sInf {y : ℕ | eligible h y = true}

noncomputable def history : ℕ → List ℕ
  | 0 => []
  | n+1 => leastNext (history n) :: history n

noncomputable def sequence (n : ℕ) : ℤ := ((history n).headD 0 : ℤ)
noncomputable def lag (d n : ℕ) : ℤ := if d ≤ n then sequence (n-d) else 0
def numerator (n : ℕ) : ℤ :=
  if n=1 then 1 else if n=2 then 2 else if n=3 then 1 else if n=5 then -1
  else if n=6 then -2 else if n=8 then -4 else 0

theorem main :
    (∀ n : ℕ, lag 0 n - 2*lag 2 n = numerator n) ∧
    (∀ k : ℕ, sequence (k+9) = 2*sequence (k+7)) ∧
    (∀ k : ℕ, sequence (2*k+7) = 10*(2:ℤ)^k ∧
      sequence (2*k+8) = 8*(2:ℤ)^k) := by
  sorry

end OMA.S_oeis_a333905_c2
