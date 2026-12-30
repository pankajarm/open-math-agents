-- corrects: mo-127043
import Mathlib

/-!
# Character sums over derangements

Source: https://mathoverflow.net/questions/127043
Credit: corrected version by @pankajarm (former edition by @vince-gonzalez).

The former edition counted the nine derangements of four objects. The
question asks for an identity of symmetric functions in every degree.

Stated here: For every natural n, specialize to N >= n pairwise distinct
rational variables. These evaluations determine the symmetric function
since the variables may range over an infinite field and every partition
of n has at most n parts. The shapes encode partitions of n padded with
zeros, in reverse order and with i added at position i (starting at 0).
Thus their entries are strictly increasing, sum to n plus the sum of the
indices, and lie in 0 <= a_i < n+N. The Schur function is the alternant
divided by the ordinary Vandermonde, which is nonzero by distinctness.

For a permutation p, chi uses Frobenius's coefficient formula. The product
of power sums for the cycles of p enumerates colorings f fixed by p, since
each cycle takes one color. Multiplication by the Vandermonde adds the
permuted exponents with the permutation sign. The coefficient at a is
the irreducible character value. The sum d runs over all derangements.
The complete homogeneous function of degree k sums the monomials of
all weakly increasing words of length k. The right side uses the falling
factorial (n)_k = n!/(n-k)! and natural subtraction for k <= n.

For any number N of distinct rational variables, without a lower bound
on N, charSeries is the series in t with coefficient of t^n equal to
the Schur sum divided by n!. Here the shapes are exactly the partitions
of n with at most N parts. We prove that this series is both
exp(-h_1 t) times the sum of h_m t^m for all m >= 0, and
exp of the sum of p_m t^m / m for all m >= 2, with p_m the sum of
the m-th powers of the variables. The linear exponential uses rescale
on PowerSeries.exp, and formalExp substitutes the zero-constant-term
argument into that same exponential. All coefficients are rational.
Summing over all partitions includes all degrees. Taking degree n in
the product and multiplying by n! gives precisely the finite convolution.

Not stated here: We define chi by the coefficient formula and leave the
identification with irreducible symmetric-group characters to Frobenius’s
theorem (Stanley, EC2, Section 7.18). We use a direct coefficient argument
in place of the Murnaghan–Nakayama route.

Earlier work. Richard P. Stanley, Enumerative Combinatorics, volume 2
(1999), Exercise 7.63(a) and its solution, gives the identity. Nathan
Lindzey asked about it on 2013-04-10. Darij Grinberg and Alex R. explained
the distinction between fixed size and all sizes in comments that day.
The coefficient convention is the classical Frobenius formula, as in
the Encyclopedia of Mathematics entry Frobenius formula.

@vince-gonzalez gave the former statement #128963 and proof #128973
(2026-11-30). Proofs of the count appeared in #179851 @faddat, #179862
@DanielZagaynov, #179866 @yhay81 and batch #180796 @Interne52105110
(2026-12-02), and #224459 @astrosumit-051 (2026-12-07). @jswiergo
reported the gap in #179900 (2026-12-02), with checks by @Treescape69
(2026-12-03), @CydeWeys (2026-12-05) and @PRabahy (2026-12-11).
@mevBlaze included the count in the automation audit #192108 (2026-12-04),
discussed by @EternalNeww (2026-12-19). The identity is already published.
Only the Lean statement and proof are claimed here.
-/

namespace OMA.S_mo_127043_c2

open Equiv Finset
open Classical

abbrev Exponents (n N : ℕ) := Fin N → Fin (n+N)

def shapes (n N : ℕ) : Finset (Exponents n N) :=
  univ.filter (fun a => StrictMono a ∧
    (∑ i, (a i : ℕ)) = n + ∑ i : Fin N, (i : ℕ))

def count {n N : ℕ} (f : Fin n → Fin N) (i : Fin N) : ℕ :=
  (univ.filter (fun j => f j = i)).card

def eps {N : ℕ} (σ : Perm (Fin N)) : ℚ := ((σ.sign : ℤ) : ℚ)

noncomputable def chi {n N : ℕ} (a : Exponents n N) (p : Perm (Fin n)) : ℚ :=
  ∑ σ : Perm (Fin N), eps σ * ∑ f : Fin n → Fin N,
    if f ∘ p = f ∧ ∀ i, count f i + (σ i : ℕ) = (a i : ℕ) then 1 else 0

noncomputable def d {n N : ℕ} (a : Exponents n N) : ℚ :=
  ∑ p : derangements (Fin n), chi a p.val

noncomputable def alt {n N : ℕ} (x : Fin N → ℚ) (a : Exponents n N) : ℚ :=
  ∑ σ : Perm (Fin N), eps σ * ∏ i, x i ^ (a (σ i) : ℕ)

noncomputable def schur {n N : ℕ} (x : Fin N → ℚ) (a : Exponents n N) : ℚ :=
  alt x a / (Matrix.vandermonde x).det

noncomputable def complete {N : ℕ} (x : Fin N → ℚ) (k : ℕ) : ℚ :=
  ∑ f : Fin k → Fin N, if Monotone f then ∏ j, x (f j) else 0

noncomputable def completeSeries {N : ℕ} (x : Fin N → ℚ) : PowerSeries ℚ :=
  PowerSeries.mk (complete x)

noncomputable def formalExp (g : PowerSeries ℚ) : PowerSeries ℚ := (PowerSeries.exp ℚ).subst g

noncomputable def powerExponent {N : ℕ} (x : Fin N → ℚ) : PowerSeries ℚ :=
  PowerSeries.mk (fun n => if 2 ≤ n then (∑ i, x i ^ n) / (n : ℚ) else 0)

noncomputable def charSeries {N : ℕ} (x : Fin N → ℚ) : PowerSeries ℚ :=
  PowerSeries.mk (fun n => (∑ a ∈ shapes n N, d a * schur x a) / (n.factorial : ℚ))

theorem main :
    (∀ (n N : ℕ), n ≤ N → ∀ (x : Fin N → ℚ), Function.Injective x →
      (∑ a ∈ shapes n N, d a * schur x a) =
        ∑ k ∈ Finset.range (n+1), (-1:ℚ)^(n-k) * (n.descFactorial k : ℚ) *
          (complete x 1)^(n-k) * complete x k) ∧
    (∀ (N : ℕ) (x : Fin N → ℚ), Function.Injective x →
      charSeries x = PowerSeries.rescale (-complete x 1) (PowerSeries.exp ℚ) * completeSeries x ∧
      charSeries x = formalExp (powerExponent x)) := by
  sorry

end OMA.S_mo_127043_c2
