import OMAStatements.S_arxiv_2104_07339_c2
import Mathlib

namespace W2104

open Finset fwdDiff

lemma shiftSum (k : ℕ) (f : ℚ → ℚ) :
    (fwdDiff (1 : ℚ))^[k] f 0 =
      ∑ j ∈ range (k + 1), ((-1 : ℚ) ^ (k - j) * (k.choose j)) * f j := by
  rw [fwdDiff_iter_eq_sum_shift]
  refine sum_congr rfl fun j _ => ?_
  rw [zsmul_eq_mul]
  push_cast
  simp

lemma powExpand (d : ℕ) (x y t : ℚ) :
    (x + t * y) ^ d = ∑ i ∈ range (d + 1), ((d.choose i : ℚ) * x ^ (d - i) * y ^ i) * t ^ i := by
  rw [add_comm, add_pow]
  refine sum_congr rfl fun i _ => ?_
  ring

lemma lowVanish (k d : ℕ) (hd : d < k) (x y : ℚ) :
    (fwdDiff (1 : ℚ))^[k] (fun t : ℚ => (x + t * y) ^ d) = 0 := by
  have : (fun t : ℚ => (x + t * y) ^ d) =
      fun t => ∑ i ∈ range k, (if i ≤ d then (d.choose i : ℚ) * x ^ (d - i) * y ^ i else 0) * t ^ i := by
    funext t
    rw [powExpand]
    have hsub : range (d + 1) ⊆ range k := by
      intro i hi; simp only [mem_range] at hi ⊢; omega
    rw [← sum_subset hsub]
    · refine sum_congr rfl fun i hi => ?_
      have : i ≤ d := by simp only [mem_range] at hi; omega
      simp [this]
    · intro i _ hi
      have : ¬ i ≤ d := by simp only [mem_range] at hi; omega
      simp [this]
  rw [this]
  exact fwdDiff_iter_sum_mul_pow_eq_zero _

lemma topValue (k : ℕ) (x y : ℚ) :
    (fwdDiff (1 : ℚ))^[k] (fun t : ℚ => (x + t * y) ^ k) 0 = (k.factorial : ℚ) * y ^ k := by
  have : (fun t : ℚ => (x + t * y) ^ k) =
      (fun t => ∑ i ∈ range k, ((k.choose i : ℚ) * x ^ (k - i) * y ^ i) * t ^ i) +
        (y ^ k) • (fun t : ℚ => t ^ k) := by
    funext t
    rw [powExpand, sum_range_succ]
    simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [this, fwdDiff_iter_add, fwdDiff_iter_const_smul, fwdDiff_iter_sum_mul_pow_eq_zero,
    fwdDiff_iter_eq_factorial]
  simp [mul_comm]

lemma polyVanish (k : ℕ) (Q : Polynomial ℚ) (hQ : Q.natDegree < k) (x y : ℚ) :
    (fwdDiff (1 : ℚ))^[k] (fun t : ℚ => Q.eval (x + t * y)) = 0 := by
  have : (fun t : ℚ => Q.eval (x + t * y)) =
      ∑ d ∈ range k, Q.coeff d • (fun t : ℚ => (x + t * y) ^ d) := by
    funext t
    rw [Polynomial.eval_eq_sum_range' hQ, Finset.sum_apply]
    rfl
  rw [this, fwdDiff_iter_finsetSum]
  refine sum_eq_zero fun d hd => ?_
  rw [fwdDiff_iter_const_smul, lowVanish k d (mem_range.mp hd), smul_zero]

end W2104

open W2104 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2104_07339_c2.main := by
  intro k Q hQ x y
  constructor
  · have h := congr_fun (polyVanish k Q hQ x y) 0
    rw [shiftSum k (fun t : ℚ => Q.eval (x + t * y))] at h
    simpa using h
  · have h := topValue k x y
    rw [shiftSum k (fun t : ℚ => (x + t * y) ^ k)] at h
    simpa using h
