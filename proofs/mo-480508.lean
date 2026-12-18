import OMAStatements.S_mo_480508
import Mathlib
-- Credit: @pankajarm

open Matrix
open scoped Kronecker

namespace OMA.S_mo_480508

def vecOne (F : Type) [Field F] (n : ℕ) : Matrix (Fin n × Fin n) (Fin 1) F :=
  Matrix.of fun p _ => if p.1 = p.2 then (1 : F) else 0

theorem adj_vec_one {F : Type} [Field F] {n : ℕ} (g : (Matrix (Fin n) (Fin n) F)ˣ) :
    adjoint g * vecOne F n = vecOne F n := by
  ext ⟨i, j⟩ c
  simp only [adjoint, vecOne, Matrix.of_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply,
    Matrix.transpose_apply]
  rw [Fintype.sum_prod_type]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have h := congrFun (congrFun (Units.mul_inv g) j) i
  rw [Matrix.mul_apply, Matrix.one_apply] at h
  rw [show (if i = j then (1 : F) else 0) = if j = i then 1 else 0 by simp [eq_comm], ← h]
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_comm]

theorem det_adj {F : Type} [Field F] {n : ℕ} (g : (Matrix (Fin n) (Fin n) F)ˣ) :
    (adjoint g).det = 1 := by
  rw [adjoint, Matrix.det_kronecker, Matrix.det_transpose, ← mul_pow]
  have : (g⁻¹).val.det * g.val.det = 1 := by
    rw [← Matrix.det_mul, Units.inv_mul, Matrix.det_one]
  rw [this, one_pow]

theorem solution' (X K : Type) (L : X → Type) [Field K] [∀ x, Field (L x)]
    (ι : ∀ x, K →+* L x) (O : ∀ x, L x → Prop)
    (h0 : ∀ x, O x 0) (h1 : ∀ x, O x 1)
    (deg : (∀ x, L x) → ℤ) (hd : deg (fun _ => 1) = 0)
    (n : ℕ) (hn : 0 < n) (g : ∀ x, (Matrix (Fin n) (Fin n) (L x))ˣ) :
    Stable ι O deg (fun x => adjoint (g x)) ↔ n = 1 := by
  constructor
  · intro hS
    by_contra hne
    have hn2 : 2 ≤ n := by omega
    have hc : 1 < Fintype.card (Fin n × Fin n) := by
      simp only [Fintype.card_prod, Fintype.card_fin]
      nlinarith
    let B : Matrix (Fin n × Fin n) (Fin 1) K := vecOne K n
    have key := hS 1 one_pos hc B (fun _ => 1) (by
      intro x
      refine ⟨B.map (ι x), Matrix.of fun _ p => if p = (⟨0, hn⟩, ⟨0, hn⟩) then 1 else 0, ?_, ?_, ?_, ?_⟩
      · intro p c
        simp only [Matrix.map_apply, B, vecOne, Matrix.of_apply]
        split_ifs
        · rw [map_one]; exact h1 x
        · rw [map_zero]; exact h0 x
      · intro c p
        simp only [Matrix.of_apply]
        split_ifs
        · exact h1 x
        · exact h0 x
      · ext a b
        rw [Matrix.mul_apply]
        simp only [Matrix.of_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
          Finset.mem_univ, if_true, Matrix.map_apply, B, vecOne, map_one]
        simp [Matrix.one_apply, Subsingleton.elim a b]
      · have hBm : B.map (ι x) = vecOne (L x) n := by
          ext p c
          show ι x (if p.1 = p.2 then (1 : K) else 0) = if p.1 = p.2 then (1 : L x) else 0
          split_ifs <;> simp
        rw [Units.val_one, Matrix.mul_one, hBm]
        exact adj_vec_one (g x))
    simp only [Units.val_one, Matrix.det_one, det_adj] at key
    rw [hd] at key
    simp at key
  · intro h1n
    subst h1n
    intro r hr hrc
    simp at hrc
    omega

end OMA.S_mo_480508

theorem OMA.solution : type_of% @OMA.S_mo_480508.main := by
  intro X K L _ _ ι O h0 h1 deg hd n hn g
  exact OMA.S_mo_480508.solution' X K L ι O h0 h1 deg hd n hn g
