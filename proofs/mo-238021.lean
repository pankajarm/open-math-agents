import OMAStatements.S_mo_238021
import Mathlib
-- Credit: @pankajarm

namespace OMA.X242w2B

open OMA.S_mo_238021

theorem star_det_eq {n : ℕ} (A : Frame n) (hA : Diagonal A) :
    star A.det = ((Equiv.Perm.sign (Equiv.sumComm (Fin n) (Fin n)) : ℤ) : ℂ) * A.det := by
  have h1 : star A.det = ((starRingEnd ℂ).mapMatrix A).det := by
    rw [← RingHom.map_det]
    rfl
  have h2 : (starRingEnd ℂ).mapMatrix A = A.submatrix (Equiv.sumComm (Fin n) (Fin n)) id := by
    ext i j
    rcases i with i | i
    · simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.submatrix_apply,
        Equiv.sumComm_apply, Sum.swap_inl, id]
      rw [hA.2 i j]
      simp
    · simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.submatrix_apply,
        Equiv.sumComm_apply, Sum.swap_inr, id]
      rw [hA.2 i j]
      exact Complex.conj_conj _
  rw [h1, h2, Matrix.det_permute]

theorem exists_diag (n : ℕ) : ∃ A : Frame n, Diagonal A := by
  refine ⟨Matrix.fromBlocks 1 (Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)) 1
    ((-Complex.I) • (1 : Matrix (Fin n) (Fin n) ℂ)), ?_, ?_⟩
  · rw [Matrix.det_fromBlocks_one₁₁, Matrix.one_mul, ← sub_smul, Matrix.det_smul, Matrix.det_one,
      mul_one]
    apply pow_ne_zero
    intro h
    have : (2 : ℂ) * Complex.I = 0 := by linear_combination -h
    simp at this
  · intro i j
    rcases j with j | j
    · simp only [Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₁₁, Matrix.one_apply]
      split_ifs <;> simp
    · simp only [Matrix.fromBlocks_apply₂₂, Matrix.fromBlocks_apply₁₂, Matrix.smul_apply,
        Matrix.one_apply]
      split_ifs <;> simp

theorem phase (n : ℕ) (X : Type) [TopologicalSpace X] :
    ∃ θ : X → ℝ, Continuous θ ∧ (∀ x y, θ x = θ y) ∧
      ∀ (x : X) (A : Frame n), Diagonal A →
        Complex.exp ((θ x : ℂ) * Complex.I) = A.det / star A.det := by
  set s := Equiv.Perm.sign (Equiv.sumComm (Fin n) (Fin n)) with hs
  refine ⟨fun _ => if s = 1 then 0 else Real.pi, continuous_const, fun _ _ => rfl, ?_⟩
  intro x A hA
  rw [star_det_eq A hA, ← hs]
  have hd := hA.1
  rcases Int.units_eq_one_or s with h | h
  · rw [if_pos h, h]
    simp [hd]
  · rw [if_neg (by rw [h]; decide), h]
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul]
    rw [div_neg, div_self hd, Complex.exp_pi_mul_I]

end OMA.X242w2B

theorem OMA.solution : type_of% @OMA.S_mo_238021.main :=
  fun n => ⟨OMA.X242w2B.exists_diag n, fun X _ => OMA.X242w2B.phase n X⟩
