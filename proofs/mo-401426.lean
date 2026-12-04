import OMAStatements.S_mo_401426
import Mathlib

namespace W267_401426

open Polynomial in
theorem coeff_formula (n : ℕ) (x : Fin n → ℝ) (i : ℕ) (hi : i < n) :
    (OMA.S_mo_401426.deletedProductSum x).coeff i =
      (i + 1 : ℝ) * (-1) ^ (n - (i + 1)) * OMA.S_mo_401426.elementarySum x (n - (i + 1)) := by
  have h1 : OMA.S_mo_401426.deletedProductSum x
      = derivative (∏ j : Fin n, (X - C (x j))) := by
    unfold OMA.S_mo_401426.deletedProductSum
    rw [derivative_prod_finset]
    simp
  rw [h1, coeff_derivative]
  have h2 : (∏ j : Fin n, (X - C (x j)) : ℝ[X])
      = ((Finset.univ.val.map x).map fun t => X - C t).prod := by
    rw [Multiset.map_map]
    rfl
  have hcard : Multiset.card ((Finset.univ : Finset (Fin n)).val.map x) = n := by simp
  rw [h2, Multiset.prod_X_sub_C_coeff _ (by rw [hcard]; omega), hcard]
  unfold OMA.S_mo_401426.elementarySum
  rw [MvPolynomial.aeval_esymm_eq_multiset_esymm]
  ring

end W267_401426

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_401426.main := by
  intro n x _
  refine ⟨fun i hi => W267_401426.coeff_formula n x i hi, ?_, ?_⟩
  · intro k _
    have h := congrArg (MvPolynomial.aeval x) (MvPolynomial.mul_esymm_eq_sum (Fin n) ℝ k)
    simp only [map_mul, map_pow, map_neg, map_one, map_natCast, map_sum] at h
    unfold OMA.S_mo_401426.elementarySum OMA.S_mo_401426.powerSum
    rw [h]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [MvPolynomial.psum]
  · intro i hi
    simp only []
    rw [W267_401426.coeff_formula n x i (by omega), W267_401426.coeff_formula n x (i+1) (by omega),
      W267_401426.coeff_formula n x (i+2) (by omega)]
    obtain ⟨k, hk⟩ : ∃ k, n = i + 3 + k := ⟨n - (i+3), by omega⟩
    subst hk
    have e1 : i + 3 + k - (i + 1) = k + 2 := by omega
    have e2 : i + 3 + k - (i + 1 + 1) = k + 1 := by omega
    have e3 : i + 3 + k - (i + 2 + 1) = k := by omega
    rw [e1, e2, e3]
    have hs : ((-1 : ℝ) ^ k) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have key : ((((i + 1 : ℕ) : ℝ) + 1) * (-1) ^ (k + 1) * OMA.S_mo_401426.elementarySum x (k + 1)) ^ 2 -
        4 * (((i : ℝ) + 1) * (-1) ^ (k + 2) * OMA.S_mo_401426.elementarySum x (k + 2)) *
          ((((i + 2 : ℕ) : ℝ) + 1) * (-1) ^ k * OMA.S_mo_401426.elementarySum x k) =
        ((i : ℝ) + 2) ^ 2 * OMA.S_mo_401426.elementarySum x (k + 1) ^ 2 -
          4 * ((i : ℝ) + 1) * ((i : ℝ) + 3) * OMA.S_mo_401426.elementarySum x (k + 2) *
            OMA.S_mo_401426.elementarySum x k := by
      push_cast
      have : ((-1 : ℝ) ^ (k + 1)) ^ 2 = 1 := by rw [pow_succ]; linear_combination hs
      have h2 : (-1 : ℝ) ^ (k + 2) * (-1) ^ k = 1 := by rw [pow_add]; linear_combination hs
      linear_combination (((i : ℝ) + 2) ^ 2 * OMA.S_mo_401426.elementarySum x (k + 1) ^ 2) * this -
        4 * ((i : ℝ) + 1) * ((i : ℝ) + 3) * OMA.S_mo_401426.elementarySum x (k + 2) *
            OMA.S_mo_401426.elementarySum x k * h2
    rw [key, sub_nonneg]
