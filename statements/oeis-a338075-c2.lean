-- corrects: oeis-a338075
import Mathlib

/-!
# A338075, corrected edition: Israel's generating function and recurrence for the diagonal

Source: https://oeis.org/A338075
Credit: @pankajarm

The entry (offset 0) is named: diagonal terms in the expansion of (1+x*y*z)/(1-x-y-z),
with data 1, 7, 96, 1770, 36330, 791406, 17909892, ...
Its formula section has, marked as conjectures, from Robert Israel (Oct 25 2020):

  G.f.: (x + 1)*LegendreP(-1/3, 1 - 54*x).
  (-27*n^2 - 27*n - 6)*a(n + 1) + (-53*n^2 - 214*n - 173)*a(n + 2)
    + (-25*n^2 - 179*n - 319)*a(n + 3) + (n^2 + 8*n + 16)*a(n + 4) = 0.

and the formula a(n) = A006480(n-1) + A006480(n) for n > 0 (Seiichi Manyama, Oct 31 2020).

What the earlier edition did: it took Manyama's formula as the definition of a(n) and
replaced the Legendre function by the series Sum_n (3n)!/(n!)^3 x^n, so the generating
function conjecture became true by definition and neither the diagonal nor the Legendre
function entered. The site's review says so.

This edition states both conjectures for the sequence of the name.
* The rational function: a formal power series F in three variables over ℚ with
  F*(1 - x - y - z) = 1 + x*y*z. Since 1 - x - y - z has constant term 1 there is exactly
  one such F; the theorem states this and then speaks about every such F.
* a(n) is the coefficient of x^n*y^n*z^n in F.
* The Legendre function of the first kind of degree ν is, in the unit disc around 1, the
  hypergeometric series P_ν(1 - 2w) = 2F1(-ν, ν+1; 1; w) (this is also the function the
  computer algebra name LegendreP stands for). With ν = -1/3 and w = 27x this is
  2F1(1/3, 2/3; 1; 27x), written here as the power series with coefficients
  (1/3)_n (2/3)_n / ((1)_n n!) * 27^n, where (q)_n is the rising factorial.
  The conjecture is stated as an identity of formal power series over ℚ.
* The recurrence is stated for all n ≥ 0.

Earlier work: the earlier edition and its proof (@ivillar statement, proof by @rexmhall09,
upstream PR 30063) derive the recurrence from Manyama's formula; that step is reused. The
entry gives Manyama's formula without proof; here it is proved from the definition (the
coefficients of 1/(1-x-y-z) are the trinomial coefficients).
-/

namespace OMA.S_oeis_a338075_c2

/-- `F` is the expansion of `(1 + x*y*z)/(1 - x - y - z)`. -/
def IsExpansion (F : MvPowerSeries (Fin 3) ℚ) : Prop :=
  F * (1 - MvPowerSeries.X 0 - MvPowerSeries.X 1 - MvPowerSeries.X 2)
    = 1 + MvPowerSeries.X 0 * MvPowerSeries.X 1 * MvPowerSeries.X 2

/-- The diagonal: the coefficient of `x^n*y^n*z^n`. -/
noncomputable def diag (F : MvPowerSeries (Fin 3) ℚ) (n : ℕ) : ℚ :=
  MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm (fun _ : Fin 3 => n)) F

/-- The hypergeometric series `2F1(a, b; c; w)` as a formal power series in `w`. -/
noncomputable def hyp (a b c : ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun n =>
    (ascPochhammer ℚ n).eval a * (ascPochhammer ℚ n).eval b
      / ((ascPochhammer ℚ n).eval c * (n.factorial : ℚ))

/-- `P_ν(1 - 2w) = 2F1(-ν, ν+1; 1; w)`: the Legendre function of degree `ν` as a power
series in `w`. -/
noncomputable def legendreNearOne (ν : ℚ) : PowerSeries ℚ := hyp (-ν) (ν + 1) 1

/-- The expansion exists and is unique, and its diagonal has Israel's generating function
`(1 + x) * P_{-1/3}(1 - 54x)` and satisfies his recurrence. -/
theorem main :
    (∃! F : MvPowerSeries (Fin 3) ℚ, IsExpansion F) ∧
    ∀ F : MvPowerSeries (Fin 3) ℚ, IsExpansion F →
      PowerSeries.mk (diag F)
          = (1 + PowerSeries.X) * PowerSeries.rescale 27 (legendreNearOne (-1 / 3)) ∧
      ∀ n : ℕ, (-27 * (n : ℚ) ^ 2 - 27 * (n : ℚ) - 6) * diag F (n + 1) +
        (-53 * (n : ℚ) ^ 2 - 214 * (n : ℚ) - 173) * diag F (n + 2) +
        (-25 * (n : ℚ) ^ 2 - 179 * (n : ℚ) - 319) * diag F (n + 3) +
        ((n : ℚ) ^ 2 + 8 * (n : ℚ) + 16) * diag F (n + 4) = 0 := by
  sorry

end OMA.S_oeis_a338075_c2
