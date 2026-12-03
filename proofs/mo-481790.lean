import OMAStatements.S_mo_481790
import Mathlib

namespace OMA.W205b

open OMA.S_mo_481790

theorem sum_ite_val {n : ℕ} (m : ℕ) (g : Fin n → ℝ) :
    ∑ k : Fin n, (if (k:ℕ) = m then g k else 0) = if h : m < n then g ⟨m, h⟩ else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨m, h⟩]
    · simp
    · intro b _ hb; rw [if_neg]; intro h'; exact hb (Fin.ext h')
    · simp
  · apply Finset.sum_eq_zero; intro k _; rw [if_neg]; intro h'; exact h (h' ▸ k.isLt)

theorem trans_sum {n : ℕ} (i : Fin n) (f : Fin n → ℝ) :
    ∑ k, transition n i k * f k = (degree n i)⁻¹ *
      ((if h : i.val + 1 < n then f ⟨i.val+1, h⟩ else 0) +
       (if h : 1 ≤ i.val then f ⟨i.val - 1, by omega⟩ else 0)) := by
  have hk : ∀ k : Fin n, transition n i k * f k = (degree n i)⁻¹ *
      ((if (k:ℕ) = i.val+1 then f k else 0) + (if (k:ℕ) = i.val - 1 ∧ 1 ≤ i.val then f k else 0)) := by
    intro k; unfold transition
    by_cases h1 : (k:ℕ) = i.val + 1
    · rw [if_pos (Or.inl h1.symm), if_pos h1, if_neg (by omega)]; ring
    · by_cases h2 : (k:ℕ) = i.val - 1 ∧ 1 ≤ i.val
      · rw [if_pos (Or.inr (by omega)), if_neg h1, if_pos h2]; ring
      · rw [if_neg (by omega), if_neg h1, if_neg h2]; ring
  rw [Finset.sum_congr rfl (fun k _ => hk k), ← Finset.mul_sum, Finset.sum_add_distrib, sum_ite_val]
  congr 2
  by_cases h : 1 ≤ i.val
  · simp only [h, and_true]; rw [sum_ite_val, dif_pos (by omega)]; simp
  · simp [h]

theorem row_sum {n : ℕ} (hn : 2 ≤ n) (i : Fin n) : ∑ k, transition n i k = 1 := by
  have := trans_sum i (fun _ => 1)
  simp only [mul_one] at this
  rw [this]; unfold degree
  by_cases h0 : i.val = 0
  · rw [if_pos (Or.inl h0), dif_pos (by omega), dif_neg (by omega)]; norm_num
  by_cases h1 : i.val + 1 = n
  · rw [if_pos (Or.inr h1), dif_neg (by omega), dif_pos (by omega)]; norm_num
  · rw [if_neg (by omega), dif_pos (by omega), dif_pos (by omega)]; norm_num

theorem trans_nonneg {n : ℕ} (i k : Fin n) : 0 ≤ transition n i k := by
  unfold transition degree; split_ifs <;> norm_num

theorem trans_le {n : ℕ} (k j : Fin n) : transition n k j ≤ (degree n k)⁻¹ := by
  unfold transition degree; split_ifs <;> norm_num

theorem pow_row {n : ℕ} (hn : 2 ≤ n) (t : ℕ) (i : Fin n) : ∑ j, ((transition n)^t) i j = 1 := by
  induction t generalizing i with
  | zero => simp [Matrix.one_apply]
  | succ t ih =>
    simp only [pow_succ, Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, row_sum hn, mul_one]
    exact ih i

theorem parity {n : ℕ} (hn : 2 ≤ n) (t : ℕ) (j : Fin n) :
    ((transition n)^t) ⟨0, by omega⟩ j ≠ 0 → (j.val + t) % 2 = 0 := by
  induction t generalizing j with
  | zero =>
    intro h
    simp only [pow_zero, Matrix.one_apply] at h
    split_ifs at h with h1
    · subst h1; simp
    · exact absurd rfl h
  | succ t ih =>
    intro h
    simp only [pow_succ, Matrix.mul_apply] at h
    obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    rw [mul_ne_zero_iff] at hk
    have h1 := ih k hk.1
    have h2 := hk.2
    unfold transition at h2
    split_ifs at h2 with hadj
    · omega
    · exact absurd rfl h2

theorem alt_aux (m : ℕ) : ∑ j ∈ Finset.range m, (-1:ℝ)^(j+1) * 2 = (-1)^m - 1 := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring

theorem alt_sum {n : ℕ} (hn : 2 ≤ n) : ∑ j : Fin n, (-1:ℝ)^(j.val) * degree n j = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n-2, by omega⟩
  unfold degree
  rw [Fin.sum_univ_eq_sum_range (fun j => (-1:ℝ)^j * (if j = 0 ∨ j + 1 = m + 2 then 1 else 2)) (m+2)]
  rw [Finset.sum_range_succ, Finset.sum_range_succ']
  have : ∀ j ∈ Finset.range m, (-1:ℝ)^(j+1) * (if j + 1 = 0 ∨ j + 1 + 1 = m + 2 then 1 else 2)
      = (-1:ℝ)^(j+1) * 2 := by
    intro j hj; rw [Finset.mem_range] at hj; rw [if_neg (by omega)]
  rw [Finset.sum_congr rfl this, alt_aux, if_pos (Or.inl rfl), if_pos (Or.inr rfl), pow_succ]
  ring

theorem deg_sum {n : ℕ} (hn : 2 ≤ n) : ∑ j : Fin n, degree n j = 2 * ((n - 1 : ℕ) : ℝ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n-2, by omega⟩
  unfold degree
  rw [Fin.sum_univ_eq_sum_range (fun j => (if j = 0 ∨ j + 1 = m + 2 then (1:ℝ) else 2)) (m+2)]
  rw [Finset.sum_range_succ, Finset.sum_range_succ']
  have : ∀ j ∈ Finset.range m, (if j + 1 = 0 ∨ j + 1 + 1 = m + 2 then (1:ℝ) else 2) = 2 := by
    intro j hj; rw [Finset.mem_range] at hj; rw [if_neg (by omega)]
  rw [Finset.sum_congr rfl this, if_pos (Or.inl rfl), if_pos (Or.inr rfl)]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [show m + 2 - 1 = m + 1 by omega]; push_cast; ring

theorem P2_le {n : ℕ} (hn : 4 ≤ n) (i j : Fin n) : ((transition n)^2) i j ≤ 3/4 := by
  rw [sq, Matrix.mul_apply]
  calc ∑ k, transition n i k * transition n k j ≤ ∑ k, transition n i k * (degree n k)⁻¹ :=
        Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left (trans_le k j) (trans_nonneg i k))
    _ ≤ 3/4 := by
      have hd : ∀ k : Fin n, (degree n k)⁻¹ ≤ 1 := by
        intro k; unfold degree; split_ifs <;> norm_num
      have hd2 : ∀ k : Fin n, k.val ≠ 0 → k.val + 1 ≠ n → (degree n k)⁻¹ = 1/2 := by
        intro k h1 h2; unfold degree; rw [if_neg (by omega)]; norm_num
      rw [trans_sum]
      by_cases h0 : i.val = 0
      · have : degree n i = 1 := by unfold degree; rw [if_pos (Or.inl h0)]
        rw [this, dif_pos (by omega), dif_neg (by omega),
          hd2 _ (show i.val + 1 ≠ 0 by omega) (show i.val + 1 + 1 ≠ n by omega)]
        norm_num
      by_cases h1 : i.val + 1 = n
      · have : degree n i = 1 := by unfold degree; rw [if_pos (Or.inr h1)]
        rw [this, dif_neg (by omega), dif_pos (by omega),
          hd2 _ (show i.val - 1 ≠ 0 by omega) (show i.val - 1 + 1 ≠ n by omega)]
        norm_num
      have : degree n i = 2 := by unfold degree; rw [if_neg (by omega)]
      rw [this, dif_pos (by omega), dif_pos (by omega)]
      by_cases h2 : i.val + 2 = n
      · rw [hd2 ⟨i.val - 1, by omega⟩ (show i.val - 1 ≠ 0 by omega) (show i.val - 1 + 1 ≠ n by omega)]
        have := hd ⟨i.val + 1, by omega⟩
        linarith
      · rw [hd2 ⟨i.val + 1, by omega⟩ (show i.val + 1 ≠ 0 by omega) (show i.val + 1 + 1 ≠ n by omega)]
        have := hd ⟨i.val - 1, by omega⟩
        linarith

end OMA.W205b

open OMA.S_mo_481790 OMA.W205b in
theorem OMA.solution : type_of% @OMA.S_mo_481790.main := by
  refine ⟨?_, ?_⟩
  · intro n hn t
    set c : ℝ := ((n - 1 : ℕ) : ℝ) with hc
    have hc1 : (1:ℝ) ≤ c := by rw [hc]; exact_mod_cast (by omega : 1 ≤ n - 1)
    set a := fun j => ((transition n)^t) ⟨0, by omega⟩ j with ha
    have hsa : ∑ j, a j = 1 := pow_row hn t _
    have hpar : ∀ j, (-1:ℝ)^(j.val + t) * a j = a j := by
      intro j
      by_cases h : a j = 0
      · rw [h, mul_zero]
      · have := parity hn t j h
        rw [Even.neg_one_pow (Nat.even_iff.2 this), one_mul]
    have hst : ∑ j : Fin n, (-1:ℝ)^(j.val) * stationary n j = 0 := by
      unfold stationary
      simp only [mul_div_assoc', ← Finset.sum_div, alt_sum hn, zero_div]
    calc (1:ℝ) = ∑ j, (-1:ℝ)^(j.val + t) * (a j - stationary n j) := by
          rw [show ∑ j, (-1:ℝ)^(j.val + t) * (a j - stationary n j)
              = ∑ j, a j - (-1)^t * ∑ j : Fin n, (-1:ℝ)^(j.val) * stationary n j from ?_]
          · rw [hsa, hst]; ring
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl; intro j _
          rw [mul_sub, hpar, pow_add]; ring
      _ ≤ ∑ j, |a j - stationary n j| := by
          apply Finset.sum_le_sum; intro j _
          rcases neg_one_pow_eq_or ℝ (j.val + t) with h | h <;> rw [h]
          · rw [one_mul]; exact le_abs_self _
          · rw [neg_one_mul]; exact neg_le_abs _
  · intro n hn μ hμ
    obtain ⟨hμ0, hμ1⟩ := hμ
    set c : ℝ := ((n - 1 : ℕ) : ℝ) with hc
    have hc20 : (20:ℝ) ≤ c := by rw [hc]; exact_mod_cast (by omega : 20 ≤ n - 1)
    set v := Matrix.vecMul μ ((transition n)^2) with hv
    have hvj : ∀ j, v j = ∑ i, μ i * ((transition n)^2) i j := by
      intro j; simp [hv, Matrix.vecMul, dotProduct]
    have hP2nn : ∀ i j, 0 ≤ ((transition n)^2) i j := by
      intro i j; rw [sq, Matrix.mul_apply]
      exact Finset.sum_nonneg (fun k _ => mul_nonneg (trans_nonneg _ _) (trans_nonneg _ _))
    have hv0 : ∀ j, 0 ≤ v j := fun j => by
      rw [hvj]; exact Finset.sum_nonneg (fun i _ => mul_nonneg (hμ0 i) (hP2nn i j))
    have hv34 : ∀ j, v j ≤ 3/4 := fun j => by
      rw [hvj]
      calc ∑ i, μ i * ((transition n)^2) i j ≤ ∑ i, μ i * (3/4) :=
            Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (P2_le (by omega) i j) (hμ0 i))
        _ = 3/4 := by rw [← Finset.sum_mul, hμ1, one_mul]
    have hv1 : ∑ j, v j = 1 := by
      simp only [hvj]
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, pow_row (n := n) (by omega) 2, mul_one, hμ1]
    have hpi0 : ∀ j, 0 ≤ stationary n j := fun j => by
      unfold stationary degree; split_ifs <;> positivity
    have hpile : ∀ j, stationary n j ≤ 1 / c := fun j => by
      unfold stationary; rw [← hc]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      unfold degree; split_ifs <;> nlinarith
    have hpi1 : ∑ j, stationary n j = 1 := by
      unfold stationary; rw [← Finset.sum_div, deg_sum (by omega), ← hc]
      field_simp
    calc ∑ j, ((v j) - stationary n j)^2 ≤ ∑ j, (v j * (3/4) + stationary n j * (1/c)) := by
          apply Finset.sum_le_sum; intro j _
          have h1 := hv0 j; have h2 := hv34 j; have h3 := hpi0 j; have h4 := hpile j
          nlinarith [mul_nonneg h1 h3, mul_le_mul_of_nonneg_left h2 h1, mul_le_mul_of_nonneg_left h4 h3]
      _ = 3/4 + 1/c := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hv1, hpi1]; ring
      _ < (9/10:ℝ)^2 := by
          have : 1 / c ≤ 1/20 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
          nlinarith
