import OMAStatements.S_oeis_a246782_c2
import Mathlib

namespace A246782C2Proof

open OMA.S_oeis_a246782_c2

lemma rpow_key (P k : ℕ) (hk : 1 ≤ k) :
    ((P : ℝ) ^ (1 + 1 / (k : ℝ))) ^ k = (P : ℝ) ^ (k + 1) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
  have hk' : (k : ℝ) ≠ 0 := by
    have : (0 : ℝ) < k := by exact_mod_cast hk
    exact this.ne'
  have e : (1 + 1 / (k : ℝ)) * (k : ℝ) = ((k + 1 : ℕ) : ℝ) := by
    push_cast
    rw [add_mul, one_mul, one_div, inv_mul_cancel₀ hk']
  rw [e, Real.rpow_natCast]

lemma lt_iff (p P k : ℕ) (hk : 1 ≤ k) :
    (p : ℝ) < (P : ℝ) ^ (1 + 1 / (k : ℝ)) ↔ p ^ k < P ^ (k + 1) := by
  have hy : 0 ≤ (P : ℝ) ^ (1 + 1 / (k : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  rw [← pow_lt_pow_iff_left₀ (Nat.cast_nonneg p) hy (by omega : k ≠ 0), rpow_key P k hk]
  norm_cast

lemma le_two (P k : ℕ) (hk : 1 ≤ k) (h : P ≤ 2 ^ k) :
    (P : ℝ) ^ (1 + 1 / (k : ℝ)) ≤ 2 * (P : ℝ) := by
  have hy : 0 ≤ (P : ℝ) ^ (1 + 1 / (k : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  rw [← pow_le_pow_iff_left₀ hy (by positivity) (by omega : k ≠ 0), rpow_key P k hk, mul_pow,
    pow_succ]
  have h' : (P : ℝ) ≤ 2 ^ k := by exact_mod_cast h
  calc (P : ℝ) ^ k * P ≤ (P : ℝ) ^ k * 2 ^ k :=
        mul_le_mul_of_nonneg_left h' (pow_nonneg (Nat.cast_nonneg _) _)
    _ = 2 ^ k * (P : ℝ) ^ k := mul_comm _ _

lemma nth_succ_le (i : ℕ) : Nat.nth Nat.Prime (i + 1) ≤ 2 * Nat.nth Nat.Prime i := by
  obtain ⟨q, hq, hlt, hle⟩ :=
    Nat.exists_prime_lt_and_le_two_mul (Nat.nth Nat.Prime i) (Nat.prime_nth_prime i).ne_zero
  have h1 : i + 1 ≤ Nat.count Nat.Prime q := by
    have := Nat.count_monotone Nat.Prime (show Nat.nth Nat.Prime i + 1 ≤ q from hlt)
    rw [Nat.count_succ, Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime] at this
    simp [Nat.prime_nth_prime] at this
    omega
  calc Nat.nth Nat.Prime (i + 1) ≤ Nat.nth Nat.Prime (Nat.count Nat.Prime q) :=
        Nat.nth_monotone Nat.infinite_setOfPred_prime h1
    _ = q := Nat.nth_count hq
    _ ≤ _ := hle

lemma nth_le_pow (i : ℕ) : Nat.nth Nat.Prime i ≤ 2 ^ (i + 1) := by
  induction i with
  | zero => simp [Nat.nth_prime_zero_eq_two]
  | succ i ih =>
    calc Nat.nth Nat.Prime (i + 1) ≤ 2 * Nat.nth Nat.Prime i := nth_succ_le i
      _ ≤ 2 * 2 ^ (i + 1) := by omega
      _ = 2 ^ (i + 1 + 1) := by ring

lemma pr_le (k : ℕ) (hk : 1 ≤ k) : pr k ≤ 2 ^ k := by
  have := nth_le_pow (k - 1)
  unfold pr
  rwa [Nat.sub_add_cancel hk] at this

lemma N_eq (k : ℕ) (hk : 1 ≤ k) :
    N k = ((Finset.Ioc (pr k) (2 * pr k)).filter
      (fun p => p.Prime ∧ p ^ k < pr k ^ (k + 1))).card := by
  unfold N
  rw [← Set.ncard_coe_finset]
  congr 1
  ext p
  simp only [Set.mem_setOf_eq, Finset.coe_filter, Finset.mem_Ioc]
  rw [lt_iff p (pr k) k hk]
  constructor
  · rintro ⟨hp, h1, h2⟩
    refine ⟨⟨h1, ?_⟩, hp, h2⟩
    have h3 : (p : ℝ) < 2 * (pr k : ℝ) :=
      ((lt_iff p (pr k) k hk).mpr h2).trans_le (le_two _ k hk (pr_le k hk))
    have h4 : p < 2 * pr k := by exact_mod_cast h3
    omega
  · rintro ⟨⟨h1, -⟩, hp, h2⟩
    exact ⟨hp, h1, h2⟩

lemma N_of (k P c : ℕ) (hk : 1 ≤ k) (hP : P.Prime) (hc : Nat.count Nat.Prime P = k - 1)
    (h : ((Finset.Ioc P (2 * P)).filter (fun p => p.Prime ∧ p ^ k < P ^ (k + 1))).card = c) :
    N k = c := by
  have hpr : pr k = P := by
    unfold pr
    rw [← hc]
    exact Nat.nth_count hP
  rw [N_eq k hk, hpr, h]

lemma n1 : N 1 = 1 :=
  N_of 1 2 1 (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
lemma n2 : N 2 = 1 :=
  N_of 2 3 1 (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
lemma n3 : N 3 = 1 :=
  N_of 3 5 1 (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
lemma n4 : N 4 = 1 :=
  N_of 4 7 1 (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
lemma n5 : N 5 = 2 :=
  N_of 5 11 2 (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
lemma n6 : N 6 = 2 :=
  N_of 6 13 2 (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
lemma n7 : N 7 = 2 :=
  N_of 7 17 2 (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
lemma n8 : N 8 = 1 :=
  N_of 8 19 1 (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
lemma n9 : N 9 = 2 :=
  N_of 9 23 2 (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
lemma n10 : N 10 = 2 :=
  N_of 10 29 2 (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
lemma n11 : N 11 = 2 :=
  N_of 11 31 2 (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
lemma n12 : N 12 = 3 :=
  N_of 12 37 3 (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
lemma n13 : N 13 = 3 :=
  N_of 13 41 3 (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
lemma n14 : N 14 = 2 :=
  N_of 14 43 2 (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
lemma n15 : N 15 = 2 :=
  N_of 15 47 2 (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
lemma n16 : N 16 = 3 :=
  N_of 16 53 3 (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
lemma n17 : N 17 = 4 :=
  N_of 17 59 4 (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
lemma n18 : N 18 = 3 :=
  N_of 18 61 3 (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
lemma n19 : N 19 = 4 :=
  N_of 19 67 4 (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
lemma n20 : N 20 = 3 :=
  N_of 20 71 3 (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
lemma n21 : N 21 = 3 :=
  N_of 21 73 3 (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
lemma n22 : N 22 = 2 :=
  N_of 22 79 2 (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
lemma n23 : N 23 = 2 :=
  N_of 23 83 2 (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
lemma n24 : N 24 = 4 :=
  N_of 24 89 4 (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
lemma n25 : N 25 = 5 :=
  N_of 25 97 5 (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
lemma n26 : N 26 = 4 :=
  N_of 26 101 4 (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
lemma n27 : N 27 = 3 :=
  N_of 27 103 3 (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
lemma n28 : N 28 = 2 :=
  N_of 28 107 2 (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
lemma n29 : N 29 = 2 :=
  N_of 29 109 2 (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
lemma n30 : N 30 = 2 :=
  N_of 30 113 2 (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
lemma n31 : N 31 = 3 :=
  N_of 31 127 3 (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
lemma n32 : N 32 = 4 :=
  N_of 32 131 4 (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
lemma n33 : N 33 = 4 :=
  N_of 33 137 4 (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
lemma n34 : N 34 = 3 :=
  N_of 34 139 3 (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
lemma n35 : N 35 = 4 :=
  N_of 35 149 4 (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
lemma n36 : N 36 = 4 :=
  N_of 36 151 4 (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
lemma n37 : N 37 = 4 :=
  N_of 37 157 4 (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
lemma n38 : N 38 = 4 :=
  N_of 38 163 4 (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
lemma n39 : N 39 = 3 :=
  N_of 39 167 3 (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
lemma n40 : N 40 = 4 :=
  N_of 40 173 4 (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)

/-- The values N(1), ..., N(40). -/
def f (k : ℕ) : ℕ := [1,1,1,1,2,2,2,1,2,2,2,3,3,2,2,3,4,3,4,3,3,2,2,4,5,4,3,2,2,2,3,4,4,3,4,4,4,4,3,4].getD (k - 1) 0

lemma vals (k : ℕ) (h1 : 1 ≤ k) (h40 : k ≤ 40) : N k = f k := by
  interval_cases k
  · rw [n1]; decide
  · rw [n2]; decide
  · rw [n3]; decide
  · rw [n4]; decide
  · rw [n5]; decide
  · rw [n6]; decide
  · rw [n7]; decide
  · rw [n8]; decide
  · rw [n9]; decide
  · rw [n10]; decide
  · rw [n11]; decide
  · rw [n12]; decide
  · rw [n13]; decide
  · rw [n14]; decide
  · rw [n15]; decide
  · rw [n16]; decide
  · rw [n17]; decide
  · rw [n18]; decide
  · rw [n19]; decide
  · rw [n20]; decide
  · rw [n21]; decide
  · rw [n22]; decide
  · rw [n23]; decide
  · rw [n24]; decide
  · rw [n25]; decide
  · rw [n26]; decide
  · rw [n27]; decide
  · rw [n28]; decide
  · rw [n29]; decide
  · rw [n30]; decide
  · rw [n31]; decide
  · rw [n32]; decide
  · rw [n33]; decide
  · rw [n34]; decide
  · rw [n35]; decide
  · rw [n36]; decide
  · rw [n37]; decide
  · rw [n38]; decide
  · rw [n39]; decide
  · rw [n40]; decide

end A246782C2Proof

open A246782C2Proof OMA.S_oeis_a246782_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a246782_c2.main := by
  refine ⟨fun k hk => le_two _ k hk (pr_le k hk), ?_, ?_, ?_⟩
  · intro k h1 h40
    rw [vals k h1 h40]
    interval_cases k <;> decide
  · ext k
    simp only [Set.mem_inter_iff, A, Set.mem_setOf_eq, Set.mem_Icc, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨h1, hN⟩, -, h40⟩
      rw [vals k h1 h40] at hN
      revert hN
      interval_cases k <;> decide
    · intro h
      rcases h with rfl | rfl | rfl | rfl | rfl <;>
        exact ⟨⟨by norm_num, by rw [vals _ (by norm_num) (by norm_num)]; decide⟩, by norm_num, by norm_num⟩
  · ext k
    simp only [Set.mem_inter_iff, A, Set.mem_setOf_eq, Set.mem_Icc, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨h1, hN⟩, -, h40⟩
      rw [vals k h1 h40] at hN
      revert hN
      interval_cases k <;> decide
    · intro h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact ⟨⟨by norm_num, by rw [vals _ (by norm_num) (by norm_num)]; decide⟩, by norm_num, by norm_num⟩
