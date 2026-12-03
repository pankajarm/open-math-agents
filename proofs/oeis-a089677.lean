import OMAStatements.S_oeis_a089677
import Mathlib

namespace OMA.W220b

open Polynomial OMA.S_oeis_a089677

noncomputable def F (n : ℕ) : ℚ := fubini n

theorem fub_rec (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (n.choose k : ℚ) * F k = 2 * F n - (if n = 0 then 1 else 0) := by
  have hc : PowerSeries.constantCoeff (2 - PowerSeries.exp ℚ) ≠ 0 := by
    have h2c : PowerSeries.constantCoeff (2 : PowerSeries ℚ) = 2 := map_ofNat _ 2
    rw [map_sub, PowerSeries.constantCoeff_exp, h2c]
    norm_num
  have h1 : fubiniSeries * (2 - PowerSeries.exp ℚ) = 1 := by
    unfold fubiniSeries
    exact PowerSeries.inv_mul_cancel _ hc
  have h2 := congrArg (PowerSeries.coeff n) h1
  have h3 : PowerSeries.coeff n (fubiniSeries * 2) = 2 * PowerSeries.coeff n fubiniSeries := by
    rw [show (2 : PowerSeries ℚ) = PowerSeries.C (2 : ℚ) from (map_ofNat PowerSeries.C 2).symm, PowerSeries.coeff_mul_C]
    ring
  rw [mul_sub, map_sub, h3, PowerSeries.coeff_mul] at h2
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h2
  simp only [PowerSeries.coeff_exp, PowerSeries.coeff_one] at h2
  have hn : (n.factorial : ℚ) ≠ 0 := by positivity
  have key : ∑ k ∈ Finset.range (n + 1), (n.choose k : ℚ) * F k =
      (n.factorial : ℚ) * ∑ k ∈ Finset.range (n + 1),
        PowerSeries.coeff k fubiniSeries * (algebraMap ℚ ℚ (1 / ((n - k).factorial : ℚ))) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    unfold F fubini
    have := Nat.choose_mul_factorial_mul_factorial hk'
    have hf : ((n - k).factorial : ℚ) ≠ 0 := by positivity
    simp only [Algebra.algebraMap_self, RingHom.id_apply]
    rw [Nat.choose_eq_factorial_div_factorial hk']
    rw [Nat.cast_div (Nat.factorial_mul_factorial_dvd_factorial hk') (by positivity)]
    push_cast
    field_simp
  rw [key]
  have : ∑ k ∈ Finset.range (n + 1),
        PowerSeries.coeff k fubiniSeries * (algebraMap ℚ ℚ (1 / ((n - k).factorial : ℚ))) =
      2 * PowerSeries.coeff n fubiniSeries - (if n = 0 then 1 else 0) := by
    split_ifs at h2 ⊢ <;> linarith
  rw [this]
  unfold F fubini
  split_ifs with h
  · subst h; simp
  · ring

theorem F_zero : F 0 = 1 := by
  have := fub_rec 0
  simp at this
  linarith

theorem F_ge (n : ℕ) : 1 ≤ F n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; rw [F_zero]
    · have hr := fub_rec n
      rw [Finset.sum_range_succ, if_neg (by omega)] at hr
      simp at hr
      have : F n = ∑ k ∈ Finset.range n, (n.choose k : ℚ) * F k := by linarith
      rw [this, ← Finset.add_sum_erase _ _ (show 0 ∈ Finset.range n by simp; omega)]
      simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, F_zero]
      have : 0 ≤ ∑ x ∈ (Finset.range n).erase 0, (n.choose x : ℚ) * F x := by
        apply Finset.sum_nonneg
        intro k hk
        have hk2 : k < n := Finset.mem_range.mp (Finset.mem_erase.mp hk).2
        have := ih k hk2
        positivity
      linarith

noncomputable def L : ℚ[X] →ₗ[ℚ] ℚ :=
  Polynomial.lsum (fun n => LinearMap.mulRight ℚ (F n))

theorem L_apply (f : ℚ[X]) : L f = f.sum (fun n a => a * F n) := by
  simp [L, Polynomial.lsum_apply]

theorem L_monomial (n : ℕ) (a : ℚ) : L (monomial n a) = a * F n := by
  rw [L_apply, Polynomial.sum_monomial_index]
  simp

theorem L_range (f : ℚ[X]) (d : ℕ) (hd : f.natDegree < d) :
    L f = ∑ j ∈ Finset.range d, f.coeff j * F j := by
  rw [L_apply, Polynomial.sum_over_range' _ (by simp) d hd]

theorem L_shift (f : ℚ[X]) : L (f.comp (1 + X)) = 2 * L f - f.eval 0 := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp only [add_comp, map_add, hp, hq, eval_add]; ring
  | monomial n a =>
    have h1 : (monomial n a).comp (1 + X) =
        ∑ k ∈ Finset.range (n + 1), monomial k (a * (n.choose k : ℚ)) := by
      rw [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, X_pow_comp, add_comm, add_pow]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [← C_mul_X_pow_eq_monomial]
      simp only [one_pow, mul_one, map_mul, map_natCast]
      ring
    rw [h1, map_sum]
    simp only [L_monomial]
    have := fub_rec n
    rw [eval_monomial]
    have h2 : ∑ k ∈ Finset.range (n + 1), a * (n.choose k : ℚ) * F k =
        a * ∑ k ∈ Finset.range (n + 1), (n.choose k : ℚ) * F k := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring
    rw [h2, this]
    split_ifs with h
    · subst h; simp; ring
    · rw [zero_pow h]; ring

noncomputable def G (m : ℕ) : ℚ[X] :=
  C ((m + 1 : ℚ)⁻¹) * (Polynomial.bernoulli (m + 1) - C ((Polynomial.bernoulli (m + 1)).eval 1))

theorem diff_eq (m : ℕ) : difference m = (G m).comp (1 + X) - (1 + X) ^ m := by
  simp [difference, G, mul_comp, sub_comp]

theorem G_shift (m : ℕ) : (G m).comp (1 + X) = G m + X ^ m := by
  simp only [G, mul_comp, sub_comp, C_comp, bernoulli_comp_one_add_X]
  have : (m + 1 : ℕ) • (X : ℚ[X]) ^ (m + 1 - 1) = C ((m + 1 : ℚ)) * X ^ m := by
    rw [nsmul_eq_mul]; simp
  rw [this]
  have h : C ((m + 1 : ℚ)⁻¹) * C ((m + 1 : ℚ)) = 1 := by
    rw [← C_mul, inv_mul_cancel₀ (by positivity), C_1]
  linear_combination (X ^ m) * h

theorem coeff_G (m j : ℕ) (hj : m + 1 < j) : (G m).coeff j = 0 := by
  rw [G, coeff_C_mul, coeff_sub, coeff_bernoulli, coeff_C, if_neg (by omega), if_neg (by omega)]
  simp

theorem coeff_G_top (m : ℕ) : (G m).coeff (m + 1) = (m + 1 : ℚ)⁻¹ := by
  rw [G, coeff_C_mul, coeff_sub, coeff_bernoulli, coeff_C, if_pos le_rfl, if_neg (by omega)]
  simp

theorem diff_eq2 (m : ℕ) : difference m = G m + X ^ m - (1 + X) ^ m := by
  rw [diff_eq, G_shift]

theorem coeff_diff (m j : ℕ) (hj : m + 1 < j) : (difference m).coeff j = 0 := by
  rw [diff_eq2, coeff_sub, coeff_add, coeff_G m j hj, coeff_X_pow, coeff_one_add_X_pow,
    Nat.choose_eq_zero_of_lt (by omega), if_neg (by omega)]
  simp

theorem coeff_diff_top (m : ℕ) : (difference m).coeff (m + 1) = (m + 1 : ℚ)⁻¹ := by
  rw [diff_eq2, coeff_sub, coeff_add, coeff_G_top, coeff_X_pow, coeff_one_add_X_pow,
    Nat.choose_eq_zero_of_lt (by omega), if_neg (by omega)]
  simp

theorem coeff_row (i j : ℕ) (hj : i < j) : (row i).coeff j = 0 := by
  cases i with
  | zero => simp [row, coeff_one]; omega
  | succ m => exact coeff_diff m j hj

theorem coeff_row_diag (i : ℕ) : (row i).coeff i ≠ 0 := by
  cases i with
  | zero => simp [row]
  | succ m =>
    show (difference m).coeff (m + 1) ≠ 0
    rw [coeff_diff_top]; positivity

theorem natDeg_row (i : ℕ) : (row i).natDegree ≤ i := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro j hj
  exact coeff_row i j (by exact_mod_cast hj)

theorem key_row (i : ℕ) :
    (L (row i) - (row i).eval (-1)) / 2 = if i = 1 then 1 else 0 := by
  cases i with
  | zero =>
    simp only [row]
    rw [show (1 : ℚ[X]) = monomial 0 1 by simp, L_monomial, F_zero]
    simp
  | succ m =>
    show (L (difference m) - (difference m).eval (-1)) / 2 = _
    have hE : (difference m).eval (-1) = (G m).eval 0 - (0 : ℚ) ^ m := by
      rw [diff_eq, eval_sub, eval_comp]
      simp
    have hL1 := L_shift (G m)
    rw [G_shift, map_add] at hL1
    have hL2 := L_shift ((X : ℚ[X]) ^ m)
    rw [X_pow_comp] at hL2
    have hL : L (difference m) = (G m).eval 0 + (0 : ℚ) ^ m := by
      rw [diff_eq, map_sub, L_shift, hL2]
      simp only [eval_pow, eval_X] at hL2 ⊢
      linarith
    rw [hE, hL]
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; simp
    · rw [zero_pow (by omega), if_neg (by omega)]; ring

theorem aux (N : ℕ) (i : Fin (N + 2)) :
    |((coefficientMatrix N)⁻¹) i 1| = OMA.S_oeis_a089677.sequence i.val := by
  set M := coefficientMatrix N with hM
  have hlow : M.IsLowerTriangular := by
    intro a b hab
    simp only [OrderDual.toDual_lt_toDual] at hab
    exact coeff_row a.val b.val hab
  have hdet : M.det ≠ 0 := by
    rw [Matrix.det_of_isLowerTriangular M hlow, Finset.prod_ne_zero_iff]
    intro a _
    exact coeff_row_diag a.val
  let v : Fin (N + 2) → ℚ := fun j => OMA.S_oeis_a089677.sequence j.val
  have hMv : M.mulVec v = fun a => if a = 1 then 1 else 0 := by
    funext a
    have hd : (row a.val).natDegree < N + 2 := lt_of_le_of_lt (natDeg_row a.val) a.isLt
    have h1 := key_row a.val
    rw [L_range _ _ hd, eval_eq_sum_range' hd] at h1
    simp only [Matrix.mulVec, dotProduct, v, hM, coefficientMatrix, OMA.S_oeis_a089677.sequence]
    rw [Fin.sum_univ_eq_sum_range (fun j => (row a.val).coeff j * ((fubini j - (-1) ^ j) / 2))]
    have hz : (a = 1) ↔ a.val = 1 := by
      constructor
      · intro h; subst h; simp
      · intro h; ext; simp [h]
    rw [if_congr hz rfl rfl, ← h1, ← Finset.sum_sub_distrib, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _
    unfold F; ring
  have hu : IsUnit M.det := isUnit_iff_ne_zero.mpr hdet
  have hv : v = M⁻¹.mulVec (fun a => if a = 1 then 1 else 0) := by
    rw [← hMv, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec]
  have hvi : v i = M⁻¹ i 1 := by
    rw [hv]
    simp [Matrix.mulVec, dotProduct]
  rw [← hvi]
  simp only [v, OMA.S_oeis_a089677.sequence]
  apply abs_of_nonneg
  have h1 := F_ge i.val
  unfold F at h1
  have h2 : ((-1 : ℚ)) ^ i.val ≤ 1 := by
    rcases neg_one_pow_eq_or ℚ i.val with h | h <;> rw [h]; norm_num
  linarith

end OMA.W220b

open OMA.S_oeis_a089677 in
theorem OMA.solution : type_of% @OMA.S_oeis_a089677.main := OMA.W220b.aux
