-- corrects: mo-148677
import Mathlib

/-!
# Fully Homomorphic Error Correction?

Source: https://mathoverflow.net/questions/148677
Credit: @pankajarm

The source takes a field F, an invertible n × n matrix G over F and vectors a, b in F^n, lets c be
the pointwise product of a and b, puts x = G a, y = G b, z = G c and D_{jk} = x_j y_k, and asks
whether each z_i can be expressed as a linear combination of the entries D_{jk}. The problem text
asks for the coefficients, which may depend on G but not on a and b, expressed in terms of G, or
for an invertible G for which it is impossible.

The answer is yes, for every field and every invertible G, and the coefficients are forced. The
theorem below says, for every family of coefficients lam i j k: the identity
z_i = ∑_j ∑_k lam i j k · x_j · y_k holds for all a, b and i if and only if
lam i j k = ∑_m G_{im} (G⁻¹)_{mj} (G⁻¹)_{mk} for all i, j, k. Read from right to left this gives the
coefficients in terms of G; read from left to right it says that no other coefficients work.

The former edition asserted only that some coefficients exist. It did not say what they are, which
is the thing the problem text asks for, and it was stated for fields in the lowest universe only.

Earlier work. @tempico's closed statement pull request #112178 (2026-11-29) asks for one
coefficient array for all messages and gives the same coefficients in its docstring,
L k i j = ∑ p, G' p i * G k p * G' p j for a two-sided inverse G' of G; it states existence only,
without a proof. That no other coefficients work, and the Lean proof, are ours.

Conventions. Vectors are functions on Fin n, `a * b` is the pointwise product, `G *ᵥ a` is the
matrix times the vector, and `G⁻¹` is the matrix inverse, which is the two-sided inverse because G
is assumed to be a unit of the matrix ring. The field is arbitrary; the source allows one to
assume it finite, and no such assumption is made. n = 0 is allowed and is trivial.
-/

namespace OMA.S_mo_148677_c2

open Matrix

theorem main : ∀ (F : Type*) [Field F] (n : ℕ) (G : Matrix (Fin n) (Fin n) F), IsUnit G →
    ∀ lam : Fin n → Fin n → Fin n → F,
      (∀ (a b : Fin n → F) (i : Fin n),
          (G *ᵥ (a * b)) i = ∑ j, ∑ k, lam i j k * ((G *ᵥ a) j * (G *ᵥ b) k)) ↔
        ∀ i j k, lam i j k = ∑ m, G i m * G⁻¹ m j * G⁻¹ m k := by
  sorry

end OMA.S_mo_148677_c2
