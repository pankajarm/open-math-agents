-- corrects: mo-448610
import Mathlib

/-!
# Sum of roots of unity

Source: https://mathoverflow.net/questions/448610
Credit: @pankajarm

The source meets the sum of ε^(2k²) over k = 0, ..., n-1, where ε is some primitive n-th root
of unity, and asks whether there is an explicit expression for it. The asker adds that
WolframAlpha returns an explicit expression for the sum with k² in place of 2k² and the root
e^(2πi/n), and that they do not know how to derive it.

The theorem below gives the explicit expression for every n ≥ 1 and every primitive n-th root
of unity, with proof. Every primitive n-th root of unity is ε = exp(2πi j/n) for exactly one j
with 0 ≤ j < n and gcd(j, n) = 1 (first part; conversely each such number is a primitive n-th
root, first claim of the second part). Write S(n, j) for the sum of the source for this ε, write
(a | b) for the Jacobi symbol, and √ for the positive real square root. Then

* n ≡ 1 mod 4:  S(n, j) = (2j | n) √n
* n ≡ 3 mod 4:  S(n, j) = (2j | n) i √n
* n ≡ 2 mod 8:  S(n, j) = 2 (j | n/2) √(n/2)
* n ≡ 6 mod 8:  S(n, j) = 2 (j | n/2) i √(n/2)
* n ≡ 4 mod 8:  S(n, j) = 0
* n ≡ 0 mod 8:  S(n, j) = 2 (1 + i^j) (n/2 | j) √(n/2)

These six cases cover every n. In the last four cases n is even, so n/2 is exact; in the last
case j is odd, as the Jacobi symbol (n/2 | j) needs. The formula holds for every natural number
j coprime to n, not only for j < n.

Earlier work. The comments on the source page identify the sum: Yemon Choi notes that for
prime n it is reminiscent of Gauss sums and links the Wikipedia article on quadratic Gauss
sums, and the asker (Saúl RM) replies that these are the generalized quadratic Gauss sums of
that article; mathworker21 then asks whether ε is not the same as ε², and the asker replies
that both are primitive roots, at least for odd n. The page has no answer and no formula. The
evaluation of such sums is classical: the sign for odd n is due to Gauss (Summatio quarumdam
serierum singularium, 1811), and closed formulas for generalized quadratic Gauss sums are in
Berndt, Evans and Williams, Gauss and Jacobi Sums (1998), Chapter 1. The former edition, stated
by @Genbox and proved by @qdrs, covered n = 3, 5, 7 up to sign: the square of the sum is
-3, 5, -7.
PythonProgrammer77 published the same evaluation, for every n and every primitive n-th root, as a
written answer on 2026-12-27 (github.com/PythonProgrammer77/open-math-agents, commit 026104698153,
research/LTS-2026-12-27-ThreeHundred/notes/mo-448610.md), from the classical Gauss sum formula.
In Lean, Google DeepMind's library github.com/google-deepmind/formal-papers (commit
73c76b4ba558, 2026-12-04), PaperLib/NumberTheory/GaussSum/Basic.lean, already evaluates
generalized quadratic Gauss sums (`genQuadGaussSum_zero_linear`, `genQuadGaussSum_gcd_reduction`),
and the evaluation here is a special case of those theorems; that file was not compiled here.
The formula is not ours, and it was in Lean before; only this Lean statement and its Lean proof
are claimed.

Conventions. `jacobiSym a b` is Mathlib's Jacobi symbol (a | b) for an integer a and a natural
number b; `Real.sqrt` is the nonnegative square root; `n / 2` is division of natural numbers.
-/

namespace OMA.S_mo_448610_c2

/-- The sum of the source for the root of unity `exp (2 π i j / n)`: the sum of its powers with
exponents `2 k ^ 2` for `k = 0, ..., n - 1`. -/
noncomputable def S (n j : ℕ) : ℂ :=
  ∑ k ∈ Finset.range n, Complex.exp (2 * Real.pi * Complex.I * j / n) ^ (2 * k ^ 2)

theorem main :
    (∀ (n : ℕ) (ε : ℂ), 0 < n → IsPrimitiveRoot ε n →
      ∃ j : ℕ, j < n ∧ Nat.Coprime j n ∧
        ε = Complex.exp (2 * Real.pi * Complex.I * j / n)) ∧
    (∀ n j : ℕ, 0 < n → Nat.Coprime j n →
      IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I * j / n)) n ∧
      (n % 4 = 1 → S n j = (jacobiSym (2 * j) n : ℂ) * (Real.sqrt n : ℂ)) ∧
      (n % 4 = 3 → S n j = (jacobiSym (2 * j) n : ℂ) * Complex.I * (Real.sqrt n : ℂ)) ∧
      (n % 8 = 2 → S n j = 2 * (jacobiSym j (n / 2) : ℂ) * (Real.sqrt (n / 2 : ℕ) : ℂ)) ∧
      (n % 8 = 6 →
        S n j = 2 * (jacobiSym j (n / 2) : ℂ) * Complex.I * (Real.sqrt (n / 2 : ℕ) : ℂ)) ∧
      (n % 8 = 4 → S n j = 0) ∧
      (n % 8 = 0 →
        S n j = 2 * (1 + Complex.I ^ j) * (jacobiSym (n / 2 : ℕ) j : ℂ)
          * (Real.sqrt (n / 2 : ℕ) : ℂ))) := by
  sorry

end OMA.S_mo_448610_c2
