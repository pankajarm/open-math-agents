-- corrects: oeis-a195415
import Mathlib.Data.Nat.Prime.Defs

/-!
# A195415: Bala's period p - 1 for every odd prime, for the integer terms of the entry

Source: https://oeis.org/A195415
Credit: @pankajarm

A195415 (Paul D. Hanna, Sep 2011; offset 1; data 1, 2, 10, 92, 1351, 28982, 855100, ...) is defined by
  Sum_{n>=1} tanh(n*x)^n = Sum_{n>=1} a(n)*4^(n-1)*x^n/n!.
The entry has one conjecture (Peter Bala, May 29 2022):

  Conjecture: Let p be prime. The sequence obtained by reducing a(n) modulo p is purely periodic with
  period p - 1. For example, modulo 7 the sequence becomes [1, 2, 3, 1, 0, 2, 1, 2, 3, 1, 0, 2, ...],
  with an apparent period of 6.

Earlier edition. The edition oeis-a195415 (statement by @garrytaulu, pull request 26436 of
lefttosolve2/open-math-agents, 2026-11-28) states this for every prime, and it was settled in the negative
with the prime 2 alone: a(1) = 1 and a(2) = 2 have different parities, while p - 1 = 1. The review of that
edition notes that the content of the conjecture, the odd primes (Bala's example is p = 7), is untouched.
This edition states the conjecture for every odd prime, with the definitions of the earlier edition
unchanged: `derivative k n h` is the n-th derivative at 0 of tanh(k x)^h, `numerator n` is the n-th
derivative at 0 of the sum, and `IsTerm n v` says that v is the n-th term, numerator n = 4^(n-1) * v.

What is claimed. For every odd prime p and every n ≥ 1 the terms a(n) and a(n + p - 1) exist as integers
(so the theorem contains that 4^(n-1) divides the n-th derivative, which the entry takes for granted) and
are congruent modulo p. A period need not be the least period, as in the earlier edition.

Earlier work.
* @mariebks, issue 183492 of lefttosolve2/open-math-agents (2026-12-02), "A195415: integrality, exact
  period 4 modulo 2, and the odd-prime-power congruence", gives a written proof (no Lean file) that every
  a(n) is an integer, that a(n) is odd exactly for n ≡ 1 (mod 4), and that
  a(n + p^(r-1) (p-1)) ≡ a(n) (mod p^r) for odd p and n ≥ r. The theorem below is the case r = 1 of that
  result together with the integrality; the result is theirs. The parity pattern and the prime powers are
  not stated here.
* M. V. Prizmic, "Bala's periodicity conjectures for twenty-three OEIS sequences with e.g.f. of the
  form G(e^x - 1)" (paper/bala_egf_periodicity.pdf in github.com/markprizmic1-source/oeis-conjecture-proofs,
  commit 09731f1 of 2026-11-28), Corollary 3, already lists A195415 among the entries for which the period
  p - 1 holds at every odd prime, as a corollary of a general theorem on e.g.f.s G(e^x - 1) first proved by
  P. Danesh (Cambridge Open Engage preprint, 2026-08-26, doi 10.33774/coe-2026-4d6jr); it passes from
  A221077 to A195415 by a(n) = A221077(n)/4^(n-1). This written proof is earlier than issue 183492, so the
  result is not new here; this edition claims only its Lean formulation and proof.
* The Omega Institute, trureturing (https://www.trureturing.org/research/oeis-a221077-tanh-power-prime-period/,
  dated 2026-09-09, linked from issue 183492), has the earliest Lean result on the sibling entry A221077, the
  derivatives without the division by 4^(n-1): a module TanhPowerPrimePeriod with the period p - 1 at odd
  primes (and its failure at p = 2) for A221077 given by the closed form
  Sum_m 2^(n-m) m! (m-1)! S(n,m) S(n+1,m); the passage from the generating function to that closed form is
  not formalized there, and the page says that A195415 is not claimed, because the divisibility by 4^(n-1)
  does not follow term by term.
* @chalu72, issue 115694 (2026-11-29), later than the page above, has a Lean proof of the period p - 1 at
  odd primes for A221077 as well.
The Lean proof of this edition was written for it and follows a route of its own: the period comes from the
eigenvectors (1-t)^a (1+t)^b, p | a+b, of the derivation (1-t^2) d/dt modulo p, and the integrality from
recurrences for the derivatives at 0 of sinh^m and sinh^m cosh.
-/

namespace OMA.S_oeis_a195415_c2

/-- The n-th derivative at zero of tanh(k x)^h. The zeroth derivative
is 1 for h=0 and 0 otherwise. For h>0 the derivative of the h-th power is
k h times the difference of the (h-1)-st and (h+1)-st powers, since
tanh'(x) = 1 - tanh(x)^2. For h=0 the prefactor gives the zero derivative. -/
def derivative (k : Nat) : Nat → Nat → Int
  | 0, h => if h = 0 then 1 else 0
  | n + 1, h => (k : Int) * (h : Int) *
      (derivative k n (h - 1) - derivative k n (h + 1))

/-- The n-th derivative of the sum at zero. Only 1 ≤ k ≤ n contribute,
because tanh(k x)^k vanishes to order k. -/
def numerator (n : Nat) : Int :=
  ((List.range n).map (fun i => derivative (i + 1) n (i + 1))).sum

/-- The exact normalized coefficient, expressed without rounding integer division. -/
def IsTerm (n : Nat) (v : Int) : Prop :=
  numerator n = (4 : Int) ^ (n - 1) * v

/-- Every odd prime p gives a period p-1 of the integer terms modulo p. -/
theorem main : ∀ p : Nat, p.Prime → p ≠ 2 → ∀ n : Nat, 1 ≤ n →
    ∃ u v : Int, IsTerm n u ∧ IsTerm (n + (p - 1)) v ∧
      u % (p : Int) = v % (p : Int) := by
  sorry

end OMA.S_oeis_a195415_c2
