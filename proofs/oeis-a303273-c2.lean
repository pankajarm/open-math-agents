import OMAStatements.S_oeis_a303273_c2
import Mathlib

namespace A303273Pf
open OMA.S_oeis_a303273_c2 Finset

/-- The count in a finite box. -/
def box (m : ℕ) : Finset (ℕ × ℕ) :=
  ((range (2 * m + 1)) ×ˢ (range (m + 1))).filter (fun p => 4 ^ p.1 * 10 ^ p.2 ≤ 10 ^ m)

theorem A_eq_box (m : ℕ) : A025742 m = (box m).card := by
  unfold A025742
  rw [← Set.ncard_coe_finset]
  congr 1
  ext ⟨i, j⟩
  simp only [Set.mem_ofPred_eq, box, coe_filter, mem_product, mem_range]
  constructor
  · intro h
    refine ⟨⟨?_, ?_⟩, h⟩
    · by_contra hi
      push Not at hi
      have h1 : 4 ^ (2 * m + 1) ≤ 4 ^ i := Nat.pow_le_pow_right (by norm_num) hi
      have h2 : 4 ^ (2 * m + 1) = 4 * 16 ^ m := by rw [pow_succ, pow_mul]; ring
      have h3 : 10 ^ m ≤ 16 ^ m := Nat.pow_le_pow_left (by norm_num) m
      have h4 : 1 ≤ 10 ^ j := Nat.one_le_pow _ _ (by norm_num)
      have h5 : 0 < 10 ^ m := by positivity
      nlinarith
    · by_contra hj
      push Not at hj
      have h1 : 10 ^ (m + 1) ≤ 10 ^ j := Nat.pow_le_pow_right (by norm_num) hj
      have h4 : 1 ≤ 4 ^ i := Nat.one_le_pow _ _ (by norm_num)
      have h2 : 10 ^ (m + 1) = 10 * 10 ^ m := by rw [pow_succ]; ring
      have h5 : 0 < 10 ^ m := by positivity
      nlinarith
  · intro h; exact h.2

/-- 4^i ≤ 10^k forces 59 i ≤ 98 k (as 10^59 < 4^98). -/
theorem log_bound (i k : ℕ) (h : 4 ^ i ≤ 10 ^ k) : 59 * i ≤ 98 * k := by
  by_contra hc
  push Not at hc
  have hlt : 98 * k + 1 ≤ 59 * i := hc
  have key : (10 : ℕ) ^ 59 < 4 ^ 98 := by norm_num
  have e1 : (4 ^ i) ^ 59 ≤ (10 ^ k) ^ 59 := Nat.pow_le_pow_left h 59
  have e2 : (10 ^ k) ^ 59 = (10 ^ 59) ^ k := by rw [← pow_mul, ← pow_mul, mul_comm]
  have e3 : (10 ^ 59) ^ k ≤ (4 ^ 98) ^ k := Nat.pow_le_pow_left key.le k
  have e4 : (4 ^ 98) ^ k = 4 ^ (98 * k) := by rw [← pow_mul]
  have e5 : (4 ^ i) ^ 59 = 4 ^ (59 * i) := by rw [← pow_mul, mul_comm]
  have e6 : 4 ^ (98 * k + 1) ≤ 4 ^ (59 * i) := Nat.pow_le_pow_right (by norm_num) hlt
  have e7 : 4 ^ (98 * k + 1) = 4 * 4 ^ (98 * k) := by rw [pow_succ]; ring
  have e8 : 0 < 4 ^ (98 * k) := by positivity
  omega

/-- Upper bound by a sum with no powers. -/
def B (m : ℕ) : ℕ := ∑ j ∈ range (m + 1), (98 * (m - j) / 59 + 1)

theorem box_le_B (m : ℕ) : (box m).card ≤ B m := by
  have hsub : box m ⊆ (range (m + 1)).biUnion
      (fun j => (range (98 * (m - j) / 59 + 1)) ×ˢ ({j} : Finset ℕ)) := by
    rintro ⟨i, j⟩ hp
    simp only [box, mem_filter, mem_product, mem_range] at hp
    obtain ⟨⟨_, hj⟩, hle⟩ := hp
    simp only [mem_biUnion, mem_product, mem_range, mem_singleton]
    refine ⟨j, hj, ?_, rfl⟩
    have hsplit : 10 ^ m = 10 ^ (m - j) * 10 ^ j := by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]
    rw [hsplit] at hle
    have h4 : 4 ^ i ≤ 10 ^ (m - j) := Nat.le_of_mul_le_mul_right hle (by positivity)
    have h5 := log_bound i (m - j) h4
    have h6 : i ≤ 98 * (m - j) / 59 := (Nat.le_div_iff_mul_le (by norm_num)).2 (by omega)
    omega
  calc (box m).card ≤ _ := card_le_card hsub
    _ ≤ ∑ j ∈ range (m + 1), ((range (98 * (m - j) / 59 + 1)) ×ˢ ({j} : Finset ℕ)).card :=
        card_biUnion_le
    _ = B m := by
        unfold B
        apply sum_congr rfl
        intro j _
        rw [card_product, card_range, card_singleton, mul_one]

theorem B_lin (m : ℕ) : 118 * B m ≤ 98 * (m * (m + 1)) + 118 * (m + 1) := by
  unfold B
  have h1 : ∀ j ∈ range (m + 1), 59 * (98 * (m - j) / 59 + 1) ≤ 98 * (m - j) + 59 := by
    intro j _
    have := Nat.mul_div_le (98 * (m - j)) 59
    omega
  have h2 : 59 * ∑ j ∈ range (m + 1), (98 * (m - j) / 59 + 1) ≤
      ∑ j ∈ range (m + 1), (98 * (m - j) + 59) := by
    rw [mul_sum]; exact sum_le_sum h1
  have h3 : ∑ j ∈ range (m + 1), (98 * (m - j) + 59) =
      98 * ∑ j ∈ range (m + 1), (m - j) + 59 * (m + 1) := by
    rw [sum_add_distrib, ← mul_sum]; simp [mul_comm]
  have h4 : ∑ j ∈ range (m + 1), (m - j) = ∑ j ∈ range (m + 1), j := by
    have := sum_range_reflect (fun j => j) (m + 1)
    simpa using this
  have h5 : (∑ j ∈ range (m + 1), j) * 2 = (m + 1) * m := by
    have := sum_range_id_mul_two (m + 1)
    simpa using this
  rw [h4] at h3
  nlinarith

theorem T_val (n : ℕ) : 2 * T (3 * n) n + 3 * n = 15 * (n * n) + 2 := by
  unfold T
  have h := Nat.choose_two_right (3 * n)
  have h2 : 2 * (3 * n).choose 2 = 3 * n * (3 * n - 1) := by
    rw [h]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self (3 * n)).two_dvd
  have h3 : 3 * n * (3 * n - 1) + 3 * n = 9 * (n * n) := by
    cases n with
    | zero => simp
    | succ k =>
      have : 3 * (k + 1) - 1 = 3 * k + 2 := by omega
      rw [this]; ring
  nlinarith

theorem big (n : ℕ) (hn : 80 ≤ n) : A025742 (3 * n - 1) < T (3 * n) n := by
  rw [A_eq_box]
  have h1 := box_le_B (3 * n - 1)
  have h2 := B_lin (3 * n - 1)
  have h3 := T_val n
  have hm : 3 * n - 1 + 1 = 3 * n := by omega
  rw [hm] at h2
  have hX : (3 * n - 1) * (3 * n) + 3 * n = 9 * (n * n) := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have : 3 * (k + 1) - 1 = 3 * k + 2 := by omega
    rw [this]; ring
  have h7 : 80 * n ≤ n * n := Nat.mul_le_mul_right n hn
  nlinarith

theorem mid (n : ℕ) (h1 : 21 ≤ n) (h2 : n ≤ 79) : B (3 * n - 1) < T (3 * n) n := by
  interval_cases n <;> decide +kernel

theorem small (n : ℕ) (h1 : 2 ≤ n) (h2 : n ≤ 19) : T (3 * n) n = A025742 (3 * n - 1) := by
  rw [A_eq_box]
  interval_cases n <;> decide +kernel

end A303273Pf

open OMA.S_oeis_a303273_c2 A303273Pf in
theorem OMA.solution : type_of% @OMA.S_oeis_a303273_c2.main := by
  refine ⟨small, fun n hn => ?_⟩
  rcases Nat.lt_or_ge n 80 with h | h
  · rw [A_eq_box]
    rcases Nat.lt_or_ge n 21 with h' | h'
    · have h20 : n = 20 := by omega
      subst h20
      decide +kernel
    · exact lt_of_le_of_lt (box_le_B _) (mid n h' (by omega))
  · exact big n h
