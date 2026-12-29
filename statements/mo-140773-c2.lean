-- corrects: mo-140773
import Mathlib

/-!
# Salem and Perron polynomials
Source: https://mathoverflow.net/questions/140773
Credit: corrected version by @pankajarm (former edition by @Aryan-Poonacha).

The former edition ruled out equality of P with a monic minimal
polynomial by its leading coefficient. It left open whether the
monic choice of sign is a Perron polynomial.

Stated here: For each of n = 1 and n = 2 there are integer polynomials
P and Q satisfying (1-t)Q = t^n P - P* with Q Salem, for which neither
P nor -P is a Perron polynomial. P* reverses the coefficients at the
actual degree of P. The examples also have P(0) nonzero, P(1) negative
and P distinct from P*. A Salem polynomial is the monic integer
minimal polynomial of a real algebraic integer a > 1 whose other
complex conjugates have modulus at most one, at least one of modulus
one. A Perron polynomial is the monic integer minimal polynomial of a
real algebraic integer b > 1 whose other conjugates have modulus
strictly below b. Conjugates are the complex roots.

Not stated here: The question asks whether the implication always
holds. Each counterexample refutes that universal claim. There is
no classification of other indices or assertion about the asymptotic
situation discussed in the comments.

Earlier work. The question of 2013-08-30 has no posted answer.
SashaKolpakov (comment 363576, 2013-08-30) discussed large indices.
Pantelis Damianou (363675, 2013-08-30) asked about reciprocity and
P.. (392177, 2013-12-28) about degree. The much different large-index
result of W. J. Floyd, Growth of planar Coxeter groups, P.V. numbers,
and Salem numbers (1992), is quoted as Lemma 1 in Alexander Kolpakov,
Deformation of finite-volume hyperbolic Coxeter polyhedra, limiting
growth rates and Pisot numbers (2011), arXiv:1105.6267. It concerns
products with cyclotomic factors for all sufficiently large indices.

@Aryan-Poonacha posted the statement and sign disproof in #101103
and #101147 (2026-11-29), then #171021 (2026-12-01).
@Genbox #150709 (2026-11-30) proposed an explicit identity and
factorization alone, proved by @caa1982 #150767 (2026-11-30)
and @DanielZagaynov #170975 (2026-12-01). @xor2k #187310
(2026-12-03) used a sign disproof at n = 4. @keeperxy #252273
(2026-12-11) proposed tactic changes in the parent proof.
@CydeWeys #235092 (2026-12-09) and @jswiergo (2026-12-18)
identified the sign issue. @Cameron-Lyons (2026-12-23) gave
the factorization of the parent witness and a second example
for the opposite sign convention in that issue. Thus the negative
answer at n = 1 was already published there. Here we use a common
quartic for both indices. Only this Lean statement and proof are claimed.
-/

namespace OMA.S_mo_140773_c2

open Polynomial

def Salem (Q : ℤ[X]) : Prop :=
  ∃ a : ℝ, 1 < a ∧ IsIntegral ℤ a ∧ Q = minpoly ℤ a ∧
    (∀ z : ℂ, Q.eval₂ (Int.castRingHom ℂ) z = 0 → z ≠ (a : ℂ) → ‖z‖ ≤ 1) ∧
    ∃ z : ℂ, Q.eval₂ (Int.castRingHom ℂ) z = 0 ∧ ‖z‖ = 1

def Perron (R : ℤ[X]) : Prop :=
  ∃ b : ℝ, 1 < b ∧ IsIntegral ℤ b ∧ R = minpoly ℤ b ∧
    ∀ z : ℂ, R.eval₂ (Int.castRingHom ℂ) z = 0 → z ≠ (b : ℂ) → ‖z‖ < b

def Counterexample (n : ℕ) (P Q : ℤ[X]) : Prop :=
  Salem Q ∧ (1 - X) * Q = X ^ n * P - P.reverse ∧
    P.eval 0 ≠ 0 ∧ P.eval 1 < 0 ∧ P ≠ P.reverse ∧
    ¬ Perron P ∧ ¬ Perron (-P)

theorem main : ∀ n : ℕ, n = 1 ∨ n = 2 → ∃ P Q : ℤ[X], Counterexample n P Q := by
  sorry

end OMA.S_mo_140773_c2
