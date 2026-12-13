import OMAStatements.S_mo_298883
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_298883

theorem weyl_pow_aux {A : Type*} [Ring A] (x d : A) (h : d * x - x * d = 1) (n : ℕ) :
    d * x ^ (n + 1) - x ^ (n + 1) * d = ((n + 1 : ℕ) : A) * x ^ n := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    have key : d * x ^ (n + 1 + 1) - x ^ (n + 1 + 1) * d =
        (d * x ^ (n + 1) - x ^ (n + 1) * d) * x + x ^ (n + 1) * (d * x - x * d) := by
      rw [pow_succ x (n + 1)]
      simp only [mul_sub, sub_mul, mul_assoc]
      abel
    rw [key, ih, h, mul_one, mul_assoc, ← pow_succ]
    push_cast
    rw [add_mul (((n : A) + 1)) 1, one_mul]

theorem weyl_all {A : Type*} [Ring A] (x d : A) (h : d * x - x * d = 1) :
    (∀ n : ℕ, d * x ^ (n + 1) - x ^ (n + 1) * d = ((n + 1 : ℕ) : A) * x ^ n) ∧
      ((fourierSwap (x, d)).2 * (fourierSwap (x, d)).1 -
        (fourierSwap (x, d)).1 * (fourierSwap (x, d)).2 = 1) ∧
      fourierSwap^[4] (x, d) = (x, d) := by
  refine ⟨weyl_pow_aux x d h, ?_, ?_⟩
  · simp only [fourierSwap, mul_neg, neg_mul, sub_neg_eq_add]
    rw [← h]
    abel
  · simp [fourierSwap, Function.iterate_succ]

theorem weyl_poly {R : Type*} [CommRing R] :
    Polynomial.derivative ∘ₗ (mulX (R := R)) - (mulX (R := R)) ∘ₗ Polynomial.derivative = 1 := by
  apply LinearMap.ext
  intro p
  simp [mulX, Polynomial.derivative_mul]

end OMA.S_mo_298883

theorem OMA.solution : type_of% @OMA.S_mo_298883.main :=
  ⟨fun x d h => OMA.S_mo_298883.weyl_all x d h, fun {_} _ => OMA.S_mo_298883.weyl_poly⟩
