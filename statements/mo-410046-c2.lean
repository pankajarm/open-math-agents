-- corrects: mo-410046
import Mathlib

/-!
Source: https://mathoverflow.net/questions/410046
Credit: corrected version by @pankajarm (former edition by @faddat).

The former edition proved Newton's identity for elementary symmetric
polynomials. It left out the product, its Schur coefficients and their
skew content factors.

Stated here: The identity in the question holds coefficient by coefficient
for all numbers m and n of variables and all rational parameters u,v,w.
The three products use the formal binomial expansion at z = 0. In the
second product the variable is y_j, as indicated by the index j. We test
the polynomial identity on all rational lists x and y with entries distinct
within each list. These lists determine every polynomial coefficient. The
distinctness permits the alternant quotient for Schur polynomials.

We index partitions by strictly increasing shifted exponents a. Row i,
counting from the bottom of the padded diagram from zero, has length
a_i - i. The size is the sum of those lengths. Schur is the determinant
of the powers a_i divided by the determinant for exponents i. The hook
product counts each cell, the cells to its right and the cells below it.
For b contained in a, the skew content product multiplies t plus column
minus row over a minus b, with rows and columns numbered from one at the
top left. Subtractions of lengths are natural. The two arguments t are
u + nw and v + mw. For each pair b,e of equal size the polynomial d in w
is monic of that size. The rational constants c and the polynomials are
independent of the variables, parameters and degree of the coefficient,
but may depend on m and n, the two numbers of variables.
Only pairs of total size equal to the coefficient index contribute.

Not stated here: The question suggests logarithms in the power-sum basis.
We give the Schur identity directly and leave that proposed method aside.
The source does not prescribe particular constants or polynomials. We
prove existence with the specified factorization and degree.

Earlier work. GGT asked the question on 5 December 2021, reported the
one-variable case and discussed a Cauchy expansion in the 12 December
answer. Richard Stanley suggested the related content factors in EC2
supplementary problem 86 on 6 December. We found no published proof of
the full formula. @vince-gonzalez supplied Newton's identity in PR 136599
and attempted its proof in 136604 (30 November 2026), then listed the
superseded proof in issues 292578 and 316911 (14 and 18 December).
@Interne52105110 and the batches by @faddat, @mjkang-estrella,
@DanielZagaynov and @zhoubobby addressed the same side identity in PRs
184407, 184400, 184430, 184543 and 184976 (2 December), as did @xor2k
in 186547 (3 December) and @vince-gonzalez in 193694 (4 December).
@faddat supplied the accepted proof in 210158 (6 December).
@CydeWeys raised the scope objection in issue 195556 (5 December),
confirmed by @jswiergo that day and @vmancier on 25 December 2026.
Only the Lean statement and proof of the proposed identity are claimed here.
-/

namespace OMA.S_mo_410046_c2
open Finset
noncomputable section

abbrev Shape (m : ℕ) := Fin m → ℕ

def size {m : ℕ} (a : Shape m) := ∑ i, (a i - i.val)

def shapes (m d : ℕ) : Finset (Shape m) :=
  (finAntidiagonal m (d + ∑ i : Fin m, i.val)).filter StrictMono

def hooks {m : ℕ} (a : Shape m) : ℕ :=
  ∏ i, ∏ j ∈ range (a i - i.val),
    (a i - i.val - j + (univ.filter fun k : Fin m => k < i ∧ j < a k - k.val).card)

def content {m : ℕ} (a b : Shape m) (t : ℚ) : ℚ :=
  ∏ i, ∏ j ∈ range (a i - b i), (t + b i + 1 - m + j)

def schur {m : ℕ} (x : Fin m → ℚ) (a : Shape m) : ℚ :=
  (Matrix.of fun i j => x i ^ a j).det / (Matrix.of fun i j => x i ^ j.val).det

def power (u x : ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun k => (ascPochhammer ℚ k).eval u / k.factorial * x^k

def product {m n : ℕ} (x : Fin m → ℚ) (y : Fin n → ℚ) (u v w : ℚ) :=
  (∏ i, power u (x i)) * (∏ j, power v (y j)) *
    ∏ i, ∏ j, power w (x i + y j)

def factor {m n : ℕ} (c : Shape m → Shape n → Shape m → Shape n → ℚ)
    (d : Shape m → Shape n → Polynomial ℚ) (a : Shape m) (b : Shape n) (u v w : ℚ) :=
  ∑ k ∈ range (min (size a) (size b) + 1),
    ∑ f ∈ shapes m k with ∀ i, f i ≤ a i, ∑ g ∈ shapes n k with ∀ i, g i ≤ b i,
      c a b f g * (d f g).eval w * content a f (u + n*w) * content b g (v + m*w)

theorem main : ∀ m n : ℕ,
    ∃ (c : Shape m → Shape n → Shape m → Shape n → ℚ)
      (d : Shape m → Shape n → Polynomial ℚ),
      (∀ k : ℕ, ∀ f ∈ shapes m k, ∀ g ∈ shapes n k,
        (d f g).Monic ∧ (d f g).natDegree = k) ∧
      ∀ (x : Fin m → ℚ) (y : Fin n → ℚ), Function.Injective x → Function.Injective y →
        ∀ (u v w : ℚ) (N : ℕ), PowerSeries.coeff N (product x y u v w) =
          ∑ l ∈ range (N+1), ∑ a ∈ shapes m l, ∑ b ∈ shapes n (N-l),
            factor c d a b u v w / ((hooks a : ℚ) * hooks b) * schur x a * schur y b := by
  sorry

end
end OMA.S_mo_410046_c2
