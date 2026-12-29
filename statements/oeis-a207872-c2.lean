-- corrects: oeis-a207872
import Mathlib.Data.Rat.Init

/-!
# OEIS A207872, the reversed-binary comment read for the numerator of Z(n,1/2)

A207872 (Clark Kimberling, Feb 21 2012, offset 1) is the denominator of Z(n,1/2),
where Z(n,x) is the n-th Zeckendorf polynomial; A207873 is the numerator of
Z(n,1/2). The comment in A207872 reads:
  Conjecture: a(n) is also the reverse binarization of the Zeckendorf
  representation of n in base Fibonacci. For example, 11 = 1x8 + 0x5 +1x3 +0x2
  + 0x1, so 11 =10100 in base Fibonacci. Now read that as binary but in reverse,
  00101 = 101 = 5 = A207873(11). - George Beck, Sep 02 2020
The list of digits below starts at the units end.

Source: https://oeis.org/A207872
Credit: corrected version by @pankajarm.

What changed. The former edition stated the comment for the sequence it is
printed under, the reduced denominator of Z(n,1/2). That fails at n = 2: the
digits are 0, 1, so Z(2,1/2) = 1/2 with denominator 2, while the reversed
binary word is 01 = 1. The comment's own example ends with A207873(11), the
numerator: Z(11,1/2) = 1/4 + 1/16 = 5/16 and 00101 = 5. This edition states the
comment for the numerator: `(atHalf bs).den` is replaced by `(atHalf bs).num`
(an integer, so the right side is cast). All definitions and hypotheses are
those of the former edition.
-/

namespace OMA.S_oeis_a207872_c2

/-- Test that two consecutive Fibonacci weights are never selected. -/
def noAdjacent : List Bool → Bool
  | [] => true
  | [_] => true
  | b :: c :: bs => !(b && c) && noAdjacent (c :: bs)

/-- Sum the selected Fibonacci weights, starting from the given pair. -/
def fibValue : List Bool → Nat → Nat → Nat
  | [], _, _ => 0
  | b :: bs, f, g => (if b then f else 0) + fibValue bs g (f + g)

/-- Evaluate the polynomial with these coefficients at the rational 1/2. -/
def atHalf : List Bool → ℚ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + atHalf bs / 2

/-- Read the low-to-high coefficient list as a high-to-low binary numeral. -/
def reversedBinary (bs : List Bool) : Nat :=
  bs.foldl (fun acc b => 2 * acc + (if b then 1 else 0)) 0

/-- For every positive index, the numerator equals the reversed binary word. -/
theorem main : ∀ n : Nat, 1 ≤ n → ∀ bs : List Bool,
    bs.getLast? = some true → noAdjacent bs = true → fibValue bs 1 2 = n →
    (atHalf bs).num = (reversedBinary bs : Int) := by
  sorry

end OMA.S_oeis_a207872_c2
