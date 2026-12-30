-- corrects: oeis-a139399
import Mathlib

/-!
# A139399: Number of steps to reach a cycle in Collatz problem

Source: https://oeis.org/A139399
Credit: @pankajarm

The entry A139399 (offset 1) is titled: number of steps to reach a cycle in the Collatz problem. Its
comment says: a(n) = A006577(n) - 2 for n > 2 (if the conjecture holds). The conjecture meant is the
Collatz conjecture: the trajectory of every positive integer under the map A006370 (x -> x/2 for
even x, x -> 3x+1 for odd x) reaches 1. A006577(n) is the number of halving and tripling steps to
reach 1, or -1 if 1 is never reached.

The theorem below states exactly this conditional claim: if every positive integer reaches 1, then
a(n) = A006577(n) - 2 for every n > 2. The equation is between integers, so there is no truncated
subtraction.

The former edition defined a(n) as the number of steps to reach one of the three numbers 1, 2, 4,
that is, it wrote the cycle 1 -> 4 -> 2 -> 1 into the definition (as the Haskell program of the entry
does). Here a(n) is defined as the title says, with no cycle named in advance: it is the least k
such that the k-th iterate of n lies on a cycle, where x lies on a cycle when some positive number
of steps leads from x back to x. That a trajectory reaching 1 meets no cycle before 4 is then part
of what has to be proved. The former edition also took as hypothesis only that the trajectory of n
itself reaches 1; here the hypothesis is the Collatz conjecture, as in the source.

Earlier work. The parent statement oeis-a139399 (credit @agchua) counts the steps to the three
numbers 1, 2, 4 and assumes only that the trajectory of n reaches 1. Complete Lean proofs of it were
merged upstream before this edition: by agchua (pull requests 22110 and 23193, 2026-11-28), by
jeanibarz (pull request 62474, 2026-11-29), and a shorter one by adamwoodland-personal (pull request
76919, 2026-11-29). Their result already gives a(n) = A006577(n) - 2 for the count of steps to the
cycle 1 -> 4 -> 2 -> 1. This edition claims only its Lean formulation and the remaining step: a point
on a cycle from which 1 is reached is one of 1, 2, 4, so the count of steps to a cycle with no cycle
named in advance is the same number. Its hypothesis, the Collatz conjecture for every positive
integer, is stronger than the parent's hypothesis on n alone; the proof uses it only for n.

Conventions. `a n` is the infimum in ℕ of the set of such k; under the hypothesis of the theorem the
set is not empty for n > 0, so the infimum is the least element (for an empty set `sInf` would give
0, a case that does not occur here). `A006577 n` is an integer, with the value -1 of the entry when
1 is never reached.
-/

namespace OMA.S_oeis_a139399_c2

/-- A006370: the Collatz map, x -> x/2 for even x and x -> 3x+1 for odd x. -/
def f (x : ℕ) : ℕ := if x % 2 = 0 then x / 2 else 3 * x + 1

/-- `x` lies on a cycle of `f`: a positive number of steps leads from `x` back to `x`. -/
def OnCycle (x : ℕ) : Prop := ∃ p : ℕ, 0 < p ∧ f^[p] x = x

/-- A139399: the number of steps for the trajectory of `n` to reach a cycle, that is, the least `k`
such that `f^[k] n` lies on a cycle. -/
noncomputable def a (n : ℕ) : ℕ := sInf {k : ℕ | OnCycle (f^[k] n)}

/-- A006577: the number of steps for the trajectory of `n` to reach 1 (the least `k` with
`f^[k] n = 1`), or -1 if 1 is never reached. -/
noncomputable def A006577 (n : ℕ) : ℤ := by
  classical
  exact if h : ∃ k : ℕ, f^[k] n = 1 then (Nat.find h : ℤ) else -1

theorem main : (∀ m : ℕ, 0 < m → ∃ k : ℕ, f^[k] m = 1) →
    ∀ n : ℕ, 2 < n → (a n : ℤ) = A006577 n - 2 := by
  sorry

end OMA.S_oeis_a139399_c2
