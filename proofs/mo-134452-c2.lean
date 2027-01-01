import OMAStatements.S_mo_134452_c2
import Mathlib

namespace W11Comm

open Matrix

lemma det_ne (n : ℕ) (A : (Matrix (Fin n) (Fin n) ℂ)ˣ) : (A : Matrix (Fin n) (Fin n) ℂ).det ≠ 0 :=
  ((Matrix.isUnit_iff_isUnit_det _).mp A.isUnit).ne_zero

lemma nec (n : ℕ) (A B : (Matrix (Fin n) (Fin n) ℂ)ˣ) (e : Fin n → ℂ)
    (h : ((↑(A * B * A⁻¹ * B⁻¹)) : Matrix (Fin n) (Fin n) ℂ) = Matrix.diagonal e) : ∏ i, e i = 1 := by
  have := congrArg Matrix.det h
  rw [Matrix.det_diagonal] at this
  rw [← this]
  simp only [Units.val_mul, Matrix.det_mul]
  have h1 : (A : Matrix (Fin n) (Fin n) ℂ).det * (↑A⁻¹ : Matrix (Fin n) (Fin n) ℂ).det = 1 := by
    rw [← Matrix.det_mul, Units.mul_inv, Matrix.det_one]
  have h2 : (B : Matrix (Fin n) (Fin n) ℂ).det * (↑B⁻¹ : Matrix (Fin n) (Fin n) ℂ).det = 1 := by
    rw [← Matrix.det_mul, Units.mul_inv, Matrix.det_one]
  linear_combination (↑B⁻¹ : Matrix (Fin n) (Fin n) ℂ).det * (B : Matrix (Fin n) (Fin n) ℂ).det * h1
    + h2

/-- Partial products `P k = ∏_{j < k} e j`. -/
noncomputable def pp {n : ℕ} (e : Fin n → ℂ) (k : ℕ) : ℂ :=
  ∏ j ∈ Finset.range k, if h : j < n then e ⟨j, h⟩ else 1

lemma pp_succ {n : ℕ} (e : Fin n → ℂ) (i : Fin n) : pp e (i.val + 1) = pp e i.val * e i := by
  simp [pp, Finset.prod_range_succ, i.isLt]

lemma pp_full {n : ℕ} (e : Fin n → ℂ) : pp e n = ∏ i, e i := by
  rw [pp, ← Fin.prod_univ_eq_prod_range (fun j => if h : j < n then e ⟨j, h⟩ else 1) n]
  simp

lemma pp_ne {n : ℕ} (e : Fin n → ℂ) (he : ∀ i, e i ≠ 0) (k : ℕ) : pp e k ≠ 0 := by
  rw [pp, Finset.prod_ne_zero_iff]
  intro j _
  split_ifs
  · exact he _
  · exact one_ne_zero

lemma comm_of (n : ℕ) (A B : (Matrix (Fin n) (Fin n) ℂ)ˣ) (E : Matrix (Fin n) (Fin n) ℂ)
    (h : (A : Matrix (Fin n) (Fin n) ℂ) * B = E * B * A) :
    ((↑(A * B * A⁻¹ * B⁻¹)) : Matrix (Fin n) (Fin n) ℂ) = E := by
  simp only [Units.val_mul]
  rw [h]
  simp [mul_assoc]

lemma suff (m : ℕ) (e : Fin (m + 1) → ℂ) (hp : ∏ i, e i = 1) :
    ∃ A B : (Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)ˣ,
      ((↑(A * B * A⁻¹ * B⁻¹)) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) = Matrix.diagonal e := by
  have he : ∀ i, e i ≠ 0 := by
    intro i hi
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hi] at hp
    exact zero_ne_one hp
  set σ := finRotate (m + 1)
  let d : Fin (m + 1) → ℂ := fun i => (pp e i.val)⁻¹
  have hd : ∀ i, d i = e i * d (σ i) := by
    intro i
    simp only [d]
    have hc := coe_finRotate i
    by_cases hi : i = Fin.last m
    · rw [if_pos hi] at hc
      rw [hc]
      have : pp e i.val * e i = 1 := by
        rw [← pp_succ, hi, Fin.val_last, pp_full, hp]
      have h00 : pp e 0 = 1 := by simp [pp]
      rw [h00, inv_one, mul_one]
      exact inv_eq_of_mul_eq_one_right this
    · rw [if_neg hi] at hc
      rw [hc, pp_succ]
      have h0 := pp_ne e he i.val
      have h1 := he i
      field_simp
  let D := Matrix.GeneralLinearGroup.mkOfDetNeZero (Matrix.diagonal d) (by
    rw [Matrix.det_diagonal, Finset.prod_ne_zero_iff]
    intro i _
    exact inv_ne_zero (pp_ne e he _))
  let P := Matrix.GeneralLinearGroup.mkOfDetNeZero (σ.permMatrix ℂ) (by
    rw [Matrix.det_permutation]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h])
  have hDv : (D : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) = Matrix.diagonal d := rfl
  have hPv : (P : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) = σ.permMatrix ℂ := rfl
  refine ⟨D, P, comm_of _ D P _ ?_⟩
  rw [hDv, hPv]
  ext i j
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_apply, Pi.single_apply]
  split_ifs with hj
  · subst hj
    rw [hd i]
    ring
  · simp

end W11Comm

theorem OMA.solution : type_of% @OMA.S_mo_134452_c2.main := by
  intro n e
  constructor
  · rintro ⟨A, B, h⟩
    exact W11Comm.nec n A B e h
  · intro hp
    cases n with
    | zero =>
      exact ⟨1, 1, Subsingleton.elim _ _⟩
    | succ m => exact W11Comm.suff m e hp
