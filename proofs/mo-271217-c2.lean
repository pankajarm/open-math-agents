import OMAStatements.S_mo_271217_c2
import Mathlib.Tactic

namespace WD271217

open Polynomial

theorem pairSum {K : Type*} [Field K] (f : ℕ → K) (n : ℕ) :
    ∑ m ∈ Finset.range (2 * n), f m = ∑ l ∈ Finset.range n, (f (2 * l) + f (2 * l + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ]
    ring

theorem oddPart {K : Type*} [Field K] (p : K[X]) (n : ℕ) (h : p.natDegree < 2 * n + 1) (x : K) :
    p.eval x - p.eval (-x) = x * ∑ l : Fin n, (x ^ 2) ^ (l : ℕ) * (2 * p.coeff (2 * (l : ℕ) + 1)) := by
  rw [Fin.sum_univ_eq_sum_range (fun l => (x ^ 2) ^ l * (2 * p.coeff (2 * l + 1))) n]
  rw [eval_eq_sum_range' h, eval_eq_sum_range' h, Finset.sum_range_succ, Finset.sum_range_succ,
    pairSum, pairSum]
  have h1 : ∀ l : ℕ, (-x) ^ (2 * l) = x ^ (2 * l) := fun l => Even.neg_pow (even_two_mul l) x
  rw [h1, add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [pow_succ, pow_succ, h1, pow_mul]
  ring

theorem coeffCast {K : Type*} [Field K] (k m : ℕ) :
    (descPochhammer K k).coeff m = (((descPochhammer ℤ k).coeff m : ℤ) : K) := by
  rw [← descPochhammer_map (Int.castRingHom K), coeff_map]
  rfl

theorem topCoeff (k : ℕ) : (descPochhammer ℤ k).coeff k = 1 := by
  have h := (monic_descPochhammer ℤ k).coeff_natDegree
  rwa [descPochhammer_natDegree] at h

theorem nextCoeff (k : ℕ) : 2 * (descPochhammer ℤ (k + 1)).coeff k = -((k : ℤ) * (k + 1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [descPochhammer_succ_right, mul_sub, coeff_sub, coeff_mul_X, coeff_mul_natCast, topCoeff,
      mul_sub, ih]
    push_cast
    ring

theorem highCoeff (k m : ℕ) (h : k < m) : (descPochhammer ℤ k).coeff m = 0 := by
  apply coeff_eq_zero_of_natDegree_lt
  rwa [descPochhammer_natDegree]

theorem prodDiag (n : ℕ) :
    ∏ j ∈ Finset.range n, (-((2 * (j : ℤ) + 2) * (2 * (j : ℤ) + 1))) =
      (-1) ^ n * ((2 * n).factorial : ℤ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ih, show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Nat.factorial_succ,
      Nat.factorial_succ]
    push_cast
    ring

noncomputable def matA (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun l j => 2 * (descPochhammer ℤ (2 * (j : ℕ) + 1)).coeff (2 * (l : ℕ) + 1)

noncomputable def matB (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun l j => 2 * (descPochhammer ℤ (2 * (j : ℕ) + 2)).coeff (2 * (l : ℕ) + 1)

theorem detA (n : ℕ) : (matA n).det = 2 ^ n := by
  rw [Matrix.det_of_isUpperTriangular]
  · simp [matA, topCoeff]
  · intro l j h
    have h' : (j : ℕ) < (l : ℕ) := h
    simp only [matA, Matrix.of_apply]
    rw [highCoeff _ _ (by omega), mul_zero]

theorem diagB (n : ℕ) (j : Fin n) :
    matB n j j = -((2 * (j : ℤ) + 2) * (2 * (j : ℤ) + 1)) := by
  simp only [matB, Matrix.of_apply]
  rw [show 2 * (j : ℕ) + 2 = (2 * (j : ℕ) + 1) + 1 by ring, nextCoeff]
  push_cast
  ring

theorem detB (n : ℕ) : (matB n).det = (-1) ^ n * ((2 * n).factorial : ℤ) := by
  rw [Matrix.det_of_isUpperTriangular]
  · rw [← prodDiag, ← Fin.prod_univ_eq_prod_range (fun j : ℕ => -((2 * (j : ℤ) + 2) * (2 * (j : ℤ) + 1))) n]
    exact Finset.prod_congr rfl (fun j _ => diagB n j)
  · intro l j h
    have h' : (j : ℕ) < (l : ℕ) := h
    simp only [matB, Matrix.of_apply]
    rw [highCoeff _ _ (by omega), mul_zero]

theorem eqA {K : Type*} [Field K] {n : ℕ} (x : Fin n → K) (hx : ∀ i, x i ≠ 0) :
    OMA.S_mo_271217_c2.oddMatrix x =
      Matrix.vandermonde (fun i => x i ^ 2) * (matA n).map (Int.cast : ℤ → K) := by
  ext i j
  simp only [OMA.S_mo_271217_c2.oddMatrix, OMA.S_mo_271217_c2.falling, Matrix.of_apply,
    Matrix.mul_apply, Matrix.vandermonde_apply, Matrix.map_apply, matA]
  rw [div_eq_iff (hx i), oddPart _ n (by rw [descPochhammer_natDegree]; omega), mul_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro l _
  rw [coeffCast]
  push_cast
  ring

theorem eqB {K : Type*} [Field K] {n : ℕ} (x : Fin n → K) (hx : ∀ i, x i ≠ 0) :
    OMA.S_mo_271217_c2.evenMatrix x =
      Matrix.vandermonde (fun i => x i ^ 2) * (matB n).map (Int.cast : ℤ → K) := by
  ext i j
  simp only [OMA.S_mo_271217_c2.evenMatrix, OMA.S_mo_271217_c2.falling, Matrix.of_apply,
    Matrix.mul_apply, Matrix.vandermonde_apply, Matrix.map_apply, matB]
  rw [div_eq_iff (hx i), oddPart _ n (by rw [descPochhammer_natDegree]; omega), mul_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro l _
  rw [coeffCast]
  push_cast
  ring

end WD271217

theorem OMA.solution : type_of% @OMA.S_mo_271217_c2.main := by
  intro n
  refine ⟨WD271217.matA n, WD271217.matB n, ?_, ?_, ?_⟩
  · intro l j h
    have h' : (j : ℕ) < (l : ℕ) := h
    constructor
    · simp only [WD271217.matA, Matrix.of_apply]
      rw [WD271217.highCoeff _ _ (by omega), mul_zero]
    · simp only [WD271217.matB, Matrix.of_apply]
      rw [WD271217.highCoeff _ _ (by omega), mul_zero]
  · intro j
    refine ⟨?_, WD271217.diagB n j⟩
    simp [WD271217.matA, WD271217.topCoeff]
  · intro K _ x hx
    refine ⟨WD271217.eqA x hx, WD271217.eqB x hx, ?_, ?_⟩
    · rw [WD271217.eqA x hx, Matrix.det_mul, Matrix.det_vandermonde, ← Int.cast_det,
        WD271217.detA]
      push_cast
      ring
    · rw [WD271217.eqB x hx, Matrix.det_mul, Matrix.det_vandermonde, ← Int.cast_det,
        WD271217.detB]
      push_cast
      ring
