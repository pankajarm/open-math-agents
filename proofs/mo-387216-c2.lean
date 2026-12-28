import OMAStatements.S_mo_387216_c2
import Mathlib

namespace OMA.S_mo_387216_c2
open Complex

theorem tensor_mul' {n : ℕ} (A B : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    tensor A * tensor B = tensor (fun j => A j * B j) := by
  ext x y
  simp only [tensor, Matrix.mul_apply, Matrix.of_apply, ← Finset.prod_mul_distrib]
  rw [Finset.prod_univ_sum]
  simp [Fintype.piFinset_univ]

theorem tensor_smul' {n : ℕ} (c : Fin n → ℂ) (A : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    tensor (fun j => c j • A j) = (∏ j, c j) • tensor A := by
  ext x y
  simp [tensor, Finset.prod_mul_distrib]

theorem tensor_one' {n : ℕ} :
    tensor (fun _ : Fin n => (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 1 := by
  ext x y
  simp [tensor, Matrix.one_apply, Finset.prod_ite_zero, funext_iff]

def ph : Pauli → Pauli → ℂ
  | .X, .Y => I | .Y, .Z => I | .Z, .X => I
  | .Y, .X => -I | .Z, .Y => -I | .X, .Z => -I
  | _, _ => 1

theorem mat_mul (p q : Pauli) : p.mat * q.mat = ph p q • (p.letterMul q).mat := by
  cases p <;> cases q <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [Pauli.mat, Pauli.letterMul, ph, Matrix.mul_apply, Fin.sum_univ_two]

theorem mat_sq (p : Pauli) : p.mat * p.mat = 1 := by
  cases p <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [Pauli.mat, Matrix.mul_apply, Fin.sum_univ_two]

theorem ph_eq (p q : Pauli) : ph p q =
    (if (p = .X ∧ q = .Y) ∨ (p = .Y ∧ q = .Z) ∨ (p = .Z ∧ q = .X) then I else 1) *
    (if (q = .X ∧ p = .Y) ∨ (q = .Y ∧ p = .Z) ∨ (q = .Z ∧ p = .X) then -I else 1) := by
  cases p <;> cases q <;> simp [ph]

theorem phase_eq {n : ℕ} (P Q : Fin n → Pauli) :
    ∏ j, ph (P j) (Q j) = I ^ cyclicSites P Q * (-I) ^ cyclicSites Q P := by
  simp only [ph_eq, Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_const,
    one_pow, mul_one, cyclicSites]

theorem S_mul {n : ℕ} (P Q : Fin n → Pauli) :
    stringMat P * stringMat Q =
      (∏ j, ph (P j) (Q j)) • stringMat (fun j => (P j).letterMul (Q j)) := by
  simp only [stringMat, tensor_mul', mat_mul]
  exact tensor_smul' _ _

theorem S_sq {n : ℕ} (P : Fin n → Pauli) : stringMat P * stringMat P = 1 := by
  simp only [stringMat, tensor_mul', mat_sq, tensor_one']

theorem key {n : ℕ} (R : Fin n → Pauli) (d c0 : ℂ) (hc : c0 ≠ 0)
    (h : d • stringMat R = c0 • (1 : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ)) :
    ∀ j, R j = .I := by
  intro j
  by_contra hj
  have hs : (R j).mat 0 0 + (R j).mat 1 1 = 0 := by
    cases hR : R j <;> simp_all [Pauli.mat]
  have e : ∀ x : Fin n → Fin 2, d * ((R j).mat (x j) (x j) *
      ∏ i ∈ Finset.univ.erase j, (R i).mat (x i) (x i)) = c0 := by
    intro x
    have := congrFun (congrFun h x) x
    simp only [stringMat, tensor, Matrix.smul_apply, Matrix.of_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one] at this
    rw [Finset.mul_prod_erase _ (fun i => (R i).mat (x i) (x i)) (Finset.mem_univ j)]
    exact this
  have h0 := e (fun _ => 0)
  beta_reduce at h0
  have h1 := e (Function.update (fun _ => 0) j 1)
  have hr : ∏ i ∈ Finset.univ.erase j, (R i).mat
      ((Function.update (fun _ => (0 : Fin 2)) j 1) i) ((Function.update (fun _ => (0 : Fin 2)) j 1) i)
      = ∏ i ∈ Finset.univ.erase j, (R i).mat 0 0 := by
    apply Finset.prod_congr rfl
    intro i hi
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [hr, Function.update_self] at h1
  apply hc
  have : c0 + c0 = 0 := by
    linear_combination (-1 : ℂ) * h0 - h1 + d * (∏ i ∈ Finset.univ.erase j, (R i).mat 0 0) * hs
  linear_combination this / 2

theorem one_inj {n : ℕ} (a b : ℂ)
    (h : a • (1 : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) = b • 1) : a = b := by
  have := congrFun (congrFun h (fun _ => 0)) (fun _ => 0)
  simpa using this

theorem phase_ne {n : ℕ} (P Q : Fin n → Pauli) : ∏ j, ph (P j) (Q j) ≠ 0 := by
  rw [phase_eq]; simp

theorem lm_I (p q : Pauli) (h : p.letterMul q = .I) : q = p := by
  cases p <;> cases q <;> simp_all [Pauli.letterMul]

end OMA.S_mo_387216_c2

open OMA.S_mo_387216_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_387216_c2.main := by
  intro n P Q
  refine ⟨fun c R => ?_, fun k => ?_⟩
  · rw [← phase_eq, S_mul]
    constructor
    · intro h
      have h2 := congrArg (fun M => stringMat (fun j => (P j).letterMul (Q j)) * M) h
      simp only [Matrix.mul_smul, S_sq, S_mul, smul_smul] at h2
      have hR := key _ _ _ (phase_ne P Q) h2.symm
      have : R = fun j => (P j).letterMul (Q j) := funext fun j => lm_I _ _ (hR j)
      subst this
      refine ⟨rfl, ?_⟩
      have h3 := congrArg (fun M => stringMat (fun j => (P j).letterMul (Q j)) * M) h
      simp only [Matrix.mul_smul, S_sq] at h3
      exact (one_inj _ _ h3).symm
    · rintro ⟨rfl, rfl⟩; rfl
  · have hT : tensor (fun j => (P j).mat * (Q j).mat) = stringMat P * stringMat Q := by
      simp only [stringMat, tensor_mul']
    rw [hT, S_mul]
    constructor
    · intro h
      have h3 := congrArg (fun M => stringMat (fun j => (P j).letterMul (Q j)) * M) h
      simp only [Matrix.mul_smul, S_sq, smul_smul] at h3
      have := one_inj _ _ h3
      have hne := phase_ne P Q
      have h4 : (∏ j, ph (P j) (Q j)) * 1 = (∏ j, ph (P j) (Q j)) * k := by
        rw [mul_one, mul_comm]; exact this
      exact (mul_left_cancel₀ hne h4).symm
    · rintro rfl; simp
