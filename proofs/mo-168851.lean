import OMAStatements.S_mo_168851
import Mathlib

namespace OMA.P168851

open Polynomial in
noncomputable def pp {R : Type} [CommRing R] (X t : R) (k : ℕ) : R[X] :=
  C X * Polynomial.X ^ k - Polynomial.X ^ (k + 1) + Polynomial.X * (Polynomial.X + C (-t)) ^ k

open Polynomial in
theorem pp_coeff_succ {R : Type} [CommRing R] (X t : R) (k m : ℕ) :
    (pp X t k).coeff (m + 1) = (if m + 1 = k then X else 0) - (if m = k then 1 else 0)
      + (-t) ^ (k - m) * (k.choose m : R) := by
  simp only [pp, coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X_mul, coeff_X_add_C_pow]
  simp

open Polynomial in
theorem pp_natDegree {R : Type} [CommRing R] (X t : R) (k : ℕ) : (pp X t k).natDegree ≤ k := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro N hN
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  rw [pp_coeff_succ]
  rcases Nat.lt_or_ge k m with h | h
  · rw [if_neg (by omega), if_neg (by omega), Nat.choose_eq_zero_of_lt h]; simp
  · have : m = k := by omega
    subst this
    simp

open Polynomial in
theorem pp_diag {R : Type} [CommRing R] (X t : R) (k : ℕ) :
    (pp X t k).coeff k = X - (k : R) * t := by
  cases k with
  | zero => simp [pp]
  | succ j =>
    rw [pp_coeff_succ]
    simp
    ring

open Polynomial in
theorem pp_eval {R : Type} [CommRing R] (X t y : R) (k : ℕ) :
    (pp X t k).eval y = (X - y) * y ^ k + y * (y - t) ^ k := by
  simp [pp]; ring

theorem detN {R : Type} [CommRing R] (n : ℕ) (X t : R) (x : Fin (n + 1) → R) :
    (Matrix.of fun (i k : Fin (n + 1)) => (X - x i) * x i ^ (k : ℕ) + x i * (x i - t) ^ (k : ℕ)).det
      = (Matrix.vandermonde x).det * ∏ i : Fin (n + 1), (X - (i.val : R) * t) := by
  have h1 : (Matrix.of fun (i k : Fin (n + 1)) => (X - x i) * x i ^ (k : ℕ) + x i * (x i - t) ^ (k : ℕ))
      = Matrix.of (fun (i j : Fin (n + 1)) => ((pp X t (j : ℕ)).eval (x i))) := by
    ext i k; simp [pp_eval]
  rw [h1, Matrix.eval_matrixOfPolynomials_eq_vandermonde_mul_matrixOfPolynomials x
    (fun j => pp X t (j : ℕ)) (fun j => pp_natDegree X t _), Matrix.det_mul,
    Matrix.det_of_isUpperTriangular (Matrix.matrixOfPolynomials_blockTriangular
      (fun j => pp X t (j : ℕ)) (fun j => pp_natDegree X t _))]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  simp [pp_diag]

theorem rhs {R : Type} [CommRing R] (n : ℕ) (X t : R) (x : Fin (n + 1) → R) :
    ∑ b : Fin (n + 1) → Bool,
        (∏ i : Fin (n + 1), (if b i then x i else X - x i)) *
          OMA.S_mo_168851.V (fun i => if b i then x i - t else x i)
      = (Matrix.of fun (i k : Fin (n + 1)) => (X - x i) * x i ^ (k : ℕ) + x i * (x i - t) ^ (k : ℕ)).det := by
  have hrow : (Matrix.of fun (i k : Fin (n + 1)) => (X - x i) * x i ^ (k : ℕ) + x i * (x i - t) ^ (k : ℕ))
      = fun i => ∑ β : Bool, (if β then x i else X - x i) •
          (fun k : Fin (n + 1) => (if β then x i - t else x i) ^ (k : ℕ)) := by
    ext i k
    simp
    ring
  rw [hrow]
  show _ = Matrix.detRowAlternating _
  rw [← AlternatingMap.coe_multilinearMap, MultilinearMap.map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [MultilinearMap.map_smul_univ, smul_eq_mul, AlternatingMap.coe_multilinearMap,
    OMA.S_mo_168851.V, ← Matrix.det_vandermonde]
  congr 1

end OMA.P168851

theorem OMA.solution : type_of% @OMA.S_mo_168851.main := by
  intro R _ n X t x
  rw [OMA.P168851.rhs, OMA.P168851.detN, OMA.S_mo_168851.V, ← Matrix.det_vandermonde, mul_comm]

