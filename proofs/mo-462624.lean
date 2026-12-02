import OMAStatements.S_mo_462624
import Mathlib

namespace OMA.S_mo_462624

private theorem w_main :
    ∀ (n : ℕ) (a : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ),
      (M n a B).transpose * Ω n * M n a B = Ω n ↔ a = 0 ∧ B.transpose = B := by
  intro n a B
  let v : Matrix (Fin n ⊕ Fin n) Unit ℝ := Matrix.of fun i _ => Sum.elim a 0 i
  let J : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := Matrix.fromBlocks 0 (-1) 1 0
  let U : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := Matrix.fromBlocks 1 B 0 1
  have hM : M n a B = Matrix.fromBlocks 1 0 v U := rfl
  have hΩ : Ω n = Matrix.fromBlocks 0 0 0 J := rfl
  have hprod : (M n a B).transpose * Ω n * M n a B =
      Matrix.fromBlocks (v.transpose * J * v) (v.transpose * J * U)
        (U.transpose * J * v) (U.transpose * J * U) := by
    rw [hM, hΩ, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp [Matrix.mul_assoc]
  have hvJ : v.transpose * J = Matrix.of fun (_ : Unit) (j : Fin n ⊕ Fin n) =>
      Sum.elim (0 : Fin n → ℝ) (fun i => -a i) j := by
    ext ⟨⟩ j
    rcases j with j | j <;>
    · simp [v, J, Matrix.mul_apply, Matrix.fromBlocks, Matrix.one_apply]
  have hvJv : v.transpose * J * v = 0 := by
    rw [hvJ]
    ext ⟨⟩ ⟨⟩
    simp [v, Matrix.mul_apply]
  have hvJU : v.transpose * J * U = Matrix.of fun (_ : Unit) (j : Fin n ⊕ Fin n) =>
      Sum.elim (0 : Fin n → ℝ) (fun i => -a i) j := by
    rw [hvJ]
    ext ⟨⟩ j
    rcases j with j | j <;>
    · simp [U, Matrix.mul_apply, Matrix.fromBlocks, Matrix.one_apply]
  have hUJv : U.transpose * J * v = Matrix.of fun i _ => Sum.elim 0 a i := by
    have hUJ : U.transpose * J = Matrix.fromBlocks (0 : Matrix (Fin n) (Fin n) ℝ) (-1) 1 (-B.transpose) := by
      simp [U, J, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
    rw [hUJ]
    ext i ⟨⟩
    rcases i with i | i <;>
    · simp [v, Matrix.mul_apply, Matrix.fromBlocks, Matrix.one_apply]
  have hUJU : U.transpose * J * U =
      Matrix.fromBlocks (0 : Matrix (Fin n) (Fin n) ℝ) (-1) 1 (B - B.transpose) := by
    simp [U, J, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, sub_eq_add_neg, add_comm]
  rw [hprod, hΩ, hvJv, hvJU, hUJv, hUJU]
  constructor
  · intro heq
    constructor
    · funext i
      have h1 := congrArg (fun X => X (Sum.inl ()) (Sum.inr (Sum.inr i))) heq
      simp only [Matrix.fromBlocks_apply₁₂, Matrix.of_apply, Sum.elim_inr, Matrix.zero_apply] at h1
      simp only [Pi.zero_apply]
      linarith
    · ext i j
      have h2 := congrArg (fun X => X (Sum.inr (Sum.inr i)) (Sum.inr (Sum.inr j))) heq
      simp only [J, Matrix.fromBlocks_apply₂₂, Matrix.sub_apply, Matrix.zero_apply] at h2
      linarith
  · rintro ⟨rfl, hB⟩
    have hv0 : Matrix.of (fun (_ : Unit) (j : Fin n ⊕ Fin n) =>
        Sum.elim (0 : Fin n → ℝ) (fun i => -(0 : Fin n → ℝ) i) j) = 0 := by
      ext ⟨⟩ j; rcases j with j | j <;> simp
    have hcol0 : Matrix.of (fun (i : Fin n ⊕ Fin n) (_ : Unit) => Sum.elim (0 : Fin n → ℝ) 0 i) = 0 := by
      ext i ⟨⟩; rcases i with i | i <;> simp
    rw [hv0, hcol0, hB, sub_self]

end OMA.S_mo_462624

theorem OMA.solution : type_of% @OMA.S_mo_462624.main := OMA.S_mo_462624.w_main
