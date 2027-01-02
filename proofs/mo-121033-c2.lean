import OMAStatements.S_mo_121033_c2
import Mathlib

namespace W121033
open OMA.S_mo_121033_c2

theorem comm {B : Type} [Ring B] {y : ℤ → B} (h : DrinfeldRel 1 y)
    (h2 : ∀ b : B, 2 * b = 0 → b = 0) (k l : ℤ) : y k * y l = y l * y k := by
  have h1 : ∀ k l : ℤ, y k * y (l + 1) - y (l + 1) * y k = y (k + 1) * y l - y l * y (k + 1) := by
    intro k l
    have := h k l
    simp only [one_pow, one_mul] at this
    rw [sub_eq_sub_iff_add_eq_add] at this ⊢
    rw [this]; abel
  have h3 : ∀ (n : ℕ) (k l : ℤ), y k * y (l + n) - y (l + n) * y k =
      y (k + n) * y l - y l * y (k + n) := by
    intro n
    induction n with
    | zero => intro k l; simp
    | succ n ih =>
      intro k l
      have a := h1 k (l + n)
      have b := ih (k + 1) l
      push_cast
      rw [← add_assoc, a, b]
      rw [show k + 1 + (n : ℤ) = k + ((n : ℤ) + 1) by ring]
  have h4 : ∀ (n : ℕ) (l : ℤ), y l * y (l + n) = y (l + n) * y l := by
    intro n l
    have := h3 n l l
    have h5 : 2 * (y l * y (l + n) - y (l + n) * y l) = 0 := by
      rw [two_mul]; nth_rw 2 [this]; abel
    exact sub_eq_zero.1 (h2 _ h5)
  rcases le_total k l with hkl | hkl
  · obtain ⟨n, rfl⟩ := Int.le.dest hkl
    exact h4 n k
  · obtain ⟨n, rfl⟩ := Int.le.dest hkl
    exact (h4 n l).symm

def y2 (k : ℤ) : Matrix (Fin 2) (Fin 2) (ZMod 2) :=
  if k % 2 = 0 then !![0, 1; 0, 0] else !![0, 0; 1, 0]

theorem y2_add (k : ℤ) : y2 (k + 1) = if k % 2 = 0 then !![0, 0; 1, 0] else !![0, 1; 0, 0] := by
  unfold y2
  by_cases h : k % 2 = 0
  · rw [if_pos h, if_neg (by omega)]
  · rw [if_neg h, if_pos (by omega)]

end W121033

theorem OMA.solution : type_of% @OMA.S_mo_121033_c2.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro A B _ _ q x φ h hq h2 k l
    refine W121033.comm (y := fun k => φ (x k)) ?_ h2 k l
    intro k l
    have := congrArg φ (h k l)
    simpa [hq] using this
  · refine ⟨Matrix (Fin 2) (Fin 2) (ZMod 2), inferInstance, W121033.y2, ?_, 0, 1, ?_⟩
    · intro k l
      rw [W121033.y2_add, W121033.y2_add]
      unfold W121033.y2
      split_ifs <;> decide
    · decide
  · refine ⟨!![0, 1; 0, 0], !![0, 0; 1, 0], by simp [Matrix.trace_fin_two], by simp [Matrix.trace_fin_two], ?_, ?_⟩
    · intro k l
      rw [Ring.lie_def, Ring.lie_def]
      ext1 i j
      fin_cases i <;> fin_cases j <;>
        simp [OMA.S_mo_121033_c2.loop, Matrix.mul_apply, -LaurentPolynomial.T_mul,
          ← LaurentPolynomial.T_add, add_comm, add_left_comm]
    · intro k l h
      have := congrFun (congrFun h 0) 0
      rw [Ring.lie_def] at this
      simp [OMA.S_mo_121033_c2.loop, Matrix.mul_apply, -LaurentPolynomial.T_mul,
          ← LaurentPolynomial.T_add] at this
      exact (LaurentPolynomial.isUnit_T (R := ℂ) (k + l)).ne_zero this
