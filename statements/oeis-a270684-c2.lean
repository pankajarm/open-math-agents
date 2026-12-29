-- corrects: oeis-a270684
import Mathlib

/-!
# OEIS A270684: First differences of number of active (ON, black) cells in Rule 190; Barker's conjectures, with the range of the recurrence corrected

Source: https://oeis.org/A270684
Conjectures: Colin Barker, Mar 21 2016.
Credit: corrected version by @pankajarm.

Entry A270684 (Robert Price, Mar 21 2016), offset 0: First differences of number of active
(ON, black) cells in n-th stage of growth of two-dimensional cellular automaton defined by
Rule 190, based on the 5-celled von Neumann neighborhood, initialized with a single black (ON)
cell at stage zero.

Formalization notes:
* Outer-totalistic 5-cell von Neumann rule 190 on `ℤ × ℤ`.
* Following `%t` (`Table[on[[i+1]] - on[[i]], ...]`), `onCount n` counts ON cells in `[-n, n]^2`
  at stage `n`, and `a n = onCount (n + 1) - onCount n : ℤ`, reproducing `4, 7, 12, 8, 20, 8, ...`.

Barker's conjectures as printed in the entry:
  a(n) = 2*(3-(-1)^n+n+(-1)^n*n) for n>1.
  a(n) = 4*n+4 for n>1 and even.
  a(n) = 8 for n>1 and odd.
  a(n) = 2*a(n-2)-a(n-4) for n>3.
  G.f.: (4+7*x+4*x^2-6*x^3-x^5) / ((1-x)^2*(1+x)^2).

What changed. The former edition stated the recurrence as printed, for n > 3. In that range it
is false: at n = 5 the right-hand side is 2*8 - 7 = 9, while a(5) = 8, and the former edition
was refuted there. The printed range is a slip: the numerator of Barker's g.f. has degree 5 and
its denominator degree 4, so the g.f. gives the recurrence exactly for n > 5. This edition states
the recurrence for n > 5 (it also happens to hold at n = 4, which is not stated here). The three
closed forms, the g.f. and all definitions are unchanged.
-/

namespace OMA.S_oeis_a270684_c2

open PowerSeries

/-- One step of the 2D outer-totalistic cellular automaton with code 190
on the 5-cell von Neumann neighborhood. -/
def step (g : ℤ → ℤ → Bool) (x y : ℤ) : Bool :=
  Nat.testBit 190 ((g x y).toNat + 2 *
    ((g (x - 1) y).toNat + (g (x + 1) y).toNat + (g x (y - 1)).toNat + (g x (y + 1)).toNat))

/-- Stage `n` of the automaton on `ℤ × ℤ` started from a single ON cell at `(0, 0)`. -/
def state : ℕ → ℤ → ℤ → Bool
  | 0 => fun x y => decide (x = 0 ∧ y = 0)
  | n + 1 => step (state n)

/-- Number of ON cells in `[-n, n]^2` at stage `n` of Rule 190. -/
def onCount (n : ℕ) : ℤ :=
  (((Finset.range (2 * n + 1) ×ˢ Finset.range (2 * n + 1)).filter fun p : ℕ × ℕ =>
    state n ((p.1 : ℤ) - n) ((p.2 : ℤ) - n)).card : ℤ)

/-- `A270684(n)`: first difference `onCount (n + 1) - onCount n`. -/
def a (n : ℕ) : ℤ := onCount (n + 1) - onCount n

theorem main :
    (∀ n : ℕ, 1 < n → a n = 2 * (3 - (-1) ^ n + (n : ℤ) + (-1) ^ n * (n : ℤ))) ∧
    (∀ n : ℕ, 1 < n → n % 2 = 0 → a n = 4 * (n : ℤ) + 4) ∧
    (∀ n : ℕ, 1 < n → n % 2 = 1 → a n = 8) ∧
    (∀ n : ℕ, 5 < n → a n = 2 * a (n - 2) - a (n - 4)) ∧
    PowerSeries.mk a * ((1 - X) ^ 2 * (1 + X) ^ 2) =
      4 + 7 * X + 4 * X ^ 2 - 6 * X ^ 3 - X ^ 5 := by
  sorry

end OMA.S_oeis_a270684_c2
