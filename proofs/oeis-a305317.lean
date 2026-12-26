import OMAStatements.S_oeis_a305317
import Mathlib

namespace OMA.A305317Proof

open OMA.S_oeis_a305317

noncomputable def comp (x : ℝ) : ℝ := (Int.fract x)⁻¹

theorem cf_add (k : ℕ) : ∀ (j : ℕ) (x : ℝ), cf (k + j) x = cf k (comp^[j] x) := by
  intro j
  induction j with
  | zero => intro x; rfl
  | succ j ih =>
    intro x
    rw [Function.iterate_succ_apply, ← ih, ← add_assoc]
    rfl

theorem cycle (x : ℕ → ℝ) (a : ℕ → ℤ) (L : ℕ) (hL : 0 < L)
    (hs : ∀ i, i < L → ⌊x i⌋ = a i ∧ comp (x i) = x ((i + 1) % L)) :
    ∀ k, cf k (x 0) = a (k % L) := by
  have it : ∀ k, comp^[k] (x 0) = x (k % L) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, (hs _ (Nat.mod_lt _ hL)).2, Nat.mod_add_mod]
  intro k
  have := cf_add 0 k (x 0)
  rw [zero_add] at this
  rw [this, it]
  exact (hs _ (Nat.mod_lt _ hL)).1

theorem step (D : ℕ) (p q a s p' q' : ℤ) (hq : 0 < q) (hq' : 0 < q') (hs0 : 0 ≤ s)
    (hs1 : s ^ 2 ≤ D) (hs2 : (D : ℤ) < (s + 1) ^ 2) (h1 : a * q ≤ p + s) (h2 : p + s < (a + 1) * q)
    (hp' : p' = a * q - p) (hD : q * q' = D - p' ^ 2) :
    ⌊((p : ℝ) + √(D : ℝ)) / q⌋ = a ∧ comp (((p : ℝ) + √(D : ℝ)) / q) = ((p' : ℝ) + √(D : ℝ)) / q' := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hq'R : (0 : ℝ) < q' := by exact_mod_cast hq'
  have hD0 : (0 : ℝ) ≤ (D : ℝ) := by positivity
  have hsq := Real.sq_sqrt hD0
  have hsR : (s : ℝ) ≤ √(D : ℝ) := by
    apply Real.le_sqrt_of_sq_le
    exact_mod_cast hs1
  have hsR2 : √(D : ℝ) < s + 1 := by
    rw [Real.sqrt_lt' (by positivity)]
    exact_mod_cast hs2
  have h1R : (a : ℝ) * q ≤ p + s := by exact_mod_cast h1
  have h2R : (p : ℝ) + s + 1 ≤ (a + 1) * q := by
    have : p + s + 1 ≤ (a + 1) * q := by omega
    exact_mod_cast this
  have hfl : ⌊((p : ℝ) + √(D : ℝ)) / q⌋ = a := by
    rw [Int.floor_eq_iff, le_div_iff₀ hqR, div_lt_iff₀ hqR]
    constructor <;> linarith
  refine ⟨hfl, ?_⟩
  unfold comp
  rw [Int.fract, hfl]
  have hp'R : (p' : ℝ) = a * q - p := by rw [hp']; push_cast; ring
  have hDR : (q : ℝ) * q' = D - p' ^ 2 := by exact_mod_cast hD
  apply inv_eq_of_mul_eq_one_right
  rw [div_sub' (ne_of_gt hqR), div_mul_div_comm, div_eq_one_iff_eq (by positivity)]
  rw [hDR, hp'R]
  linear_combination hsq

theorem period_of (x : ℝ) (block : List ℤ) (L : ℕ) (hlen : block.length = L) (hL : 0 < L)
    (h : ∀ k, cf k x = block.getD (k % L) 0)
    (hmin : ∀ q, q < L → 0 < q → ∃ k, k < L ∧ block.getD ((k + q) % L) 0 ≠ block.getD k 0) :
    PurePeriod x block ∧ HasPeriodLength (fun k => cf k x) L := by
  refine ⟨fun k => by rw [h, hlen], hL, fun k => by simp only [h, Nat.add_mod_right], ?_⟩
  intro q hq hqL
  obtain ⟨k, hk, hne⟩ := hmin q hqL hq
  refine ⟨k, ?_⟩
  simp only [h]
  rwa [Nat.mod_eq_of_lt hk]

theorem X1 : ∀ k, cf k (((1 + √5) / 2 : ℝ)) = ([1] : List ℤ).getD (k % 1) 0 := by
  have hs : ∀ i, i < 1 → ⌊([(1 + √5) / 2] : List ℝ).getD i 0⌋ = ([1] : List ℤ).getD i 0 ∧
      comp (([(1 + √5) / 2] : List ℝ).getD i 0) = ([(1 + √5) / 2] : List ℝ).getD ((i + 1) % 1) 0 := by
    intro i hi
    interval_cases i
    · have h := step 5 1 2 1 2 1 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      push_cast at h
      simpa using h
  exact cycle _ _ 1 (by norm_num) hs

theorem X2 : ∀ k, cf k (((1 + √2) / 1 : ℝ)) = ([2] : List ℤ).getD (k % 1) 0 := by
  have hs : ∀ i, i < 1 → ⌊([(1 + √2) / 1] : List ℝ).getD i 0⌋ = ([2] : List ℤ).getD i 0 ∧
      comp (([(1 + √2) / 1] : List ℝ).getD i 0) = ([(1 + √2) / 1] : List ℝ).getD ((i + 1) % 1) 0 := by
    intro i hi
    interval_cases i
    · have h := step 2 1 1 2 1 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      push_cast at h
      simpa using h
  exact cycle _ _ 1 (by norm_num) hs

theorem X3 : ∀ k, cf k (((9 + √221) / 10 : ℝ)) = ([2, 2, 1, 1] : List ℤ).getD (k % 4) 0 := by
  have hs : ∀ i, i < 4 → ⌊([(9 + √221) / 10, (11 + √221) / 10, (9 + √221) / 14, (5 + √221) / 14] : List ℝ).getD i 0⌋ = ([2, 2, 1, 1] : List ℤ).getD i 0 ∧
      comp (([(9 + √221) / 10, (11 + √221) / 10, (9 + √221) / 14, (5 + √221) / 14] : List ℝ).getD i 0) = ([(9 + √221) / 10, (11 + √221) / 10, (9 + √221) / 14, (5 + √221) / 14] : List ℝ).getD ((i + 1) % 4) 0 := by
    intro i hi
    interval_cases i
    · have h := step 221 9 10 2 14 11 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      push_cast at h
      simpa using h
    · have h := step 221 11 10 2 14 9 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      push_cast at h
      simpa using h
    · have h := step 221 9 14 1 14 5 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      push_cast at h
      simpa using h
    · have h := step 221 5 14 1 14 9 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      push_cast at h
      simpa using h
  exact cycle _ _ 4 (by norm_num) hs

theorem X4 : ∀ k, cf k (((23 + √1517) / 26 : ℝ)) = ([2, 2, 1, 1, 1, 1] : List ℤ).getD (k % 6) 0 := by
  have hs : ∀ i, i < 6 → ⌊([(23 + √1517) / 26, (29 + √1517) / 26, (23 + √1517) / 38, (15 + √1517) / 34, (19 + √1517) / 34, (15 + √1517) / 38] : List ℝ).getD i 0⌋ = ([2, 2, 1, 1, 1, 1] : List ℤ).getD i 0 ∧
      comp (([(23 + √1517) / 26, (29 + √1517) / 26, (23 + √1517) / 38, (15 + √1517) / 34, (19 + √1517) / 34, (15 + √1517) / 38] : List ℝ).getD i 0) = ([(23 + √1517) / 26, (29 + √1517) / 26, (23 + √1517) / 38, (15 + √1517) / 34, (19 + √1517) / 34, (15 + √1517) / 38] : List ℝ).getD ((i + 1) % 6) 0 := by
    intro i hi
    interval_cases i
    · have h := step 1517 23 26 2 38 29 26 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      push_cast at h
      simpa using h
    · have h := step 1517 29 26 2 38 23 38 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      push_cast at h
      simpa using h
    · have h := step 1517 23 38 1 38 15 34 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      push_cast at h
      simpa using h
    · have h := step 1517 15 34 1 38 19 34 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      push_cast at h
      simpa using h
    · have h := step 1517 19 34 1 38 15 38 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      push_cast at h
      simpa using h
    · have h := step 1517 15 38 1 38 23 26 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      push_cast at h
      simpa using h
  exact cycle _ _ 6 (by norm_num) hs

theorem X5 : ∀ k, cf k (((53 + √7565) / 58 : ℝ)) = ([2, 2, 2, 2, 1, 1] : List ℤ).getD (k % 6) 0 := by
  have hs : ∀ i, i < 6 → ⌊([(53 + √7565) / 58, (63 + √7565) / 62, (61 + √7565) / 62, (63 + √7565) / 58, (53 + √7565) / 82, (29 + √7565) / 82] : List ℝ).getD i 0⌋ = ([2, 2, 2, 2, 1, 1] : List ℤ).getD i 0 ∧
      comp (([(53 + √7565) / 58, (63 + √7565) / 62, (61 + √7565) / 62, (63 + √7565) / 58, (53 + √7565) / 82, (29 + √7565) / 82] : List ℝ).getD i 0) = ([(53 + √7565) / 58, (63 + √7565) / 62, (61 + √7565) / 62, (63 + √7565) / 58, (53 + √7565) / 82, (29 + √7565) / 82] : List ℝ).getD ((i + 1) % 6) 0 := by
    intro i hi
    interval_cases i
    · have h := step 7565 53 58 2 86 63 62 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      push_cast at h
      simpa using h
    · have h := step 7565 63 62 2 86 61 62 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      push_cast at h
      simpa using h
    · have h := step 7565 61 62 2 86 63 58 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      push_cast at h
      simpa using h
    · have h := step 7565 63 58 2 86 53 82 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      push_cast at h
      simpa using h
    · have h := step 7565 53 82 1 86 29 82 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      push_cast at h
      simpa using h
    · have h := step 7565 29 82 1 86 53 58 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      push_cast at h
      simpa using h
  exact cycle _ _ 6 (by norm_num) hs


end OMA.A305317Proof

open OMA.A305317Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a305317.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨⟨by positivity, ?_⟩, ?_⟩
    · have h := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
      push_cast
      linear_combination (1 / 4 : ℝ) * h
    · have := period_of ((1 + √5) / 2) [1] 1 rfl (by norm_num) X1 (by decide)
      exact this
  · refine ⟨⟨by positivity, ?_⟩, ?_⟩
    · have h := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
      push_cast
      linear_combination (2 / 1 : ℝ) * h
    · have := period_of ((1 + √2) / 1) [2] 1 rfl (by norm_num) X2 (by decide)
      rw [div_one] at this; exact this
  · refine ⟨⟨by positivity, ?_⟩, ?_⟩
    · have h := Real.sq_sqrt (show (0 : ℝ) ≤ 221 by norm_num)
      push_cast
      linear_combination (5 / 100 : ℝ) * h
    · have := period_of ((9 + √221) / 10) [2, 2, 1, 1] 4 rfl (by norm_num) X3 (by decide)
      exact this
  · refine ⟨⟨by positivity, ?_⟩, ?_⟩
    · have h := Real.sq_sqrt (show (0 : ℝ) ≤ 1517 by norm_num)
      push_cast
      linear_combination (13 / 676 : ℝ) * h
    · have := period_of ((23 + √1517) / 26) [2, 2, 1, 1, 1, 1] 6 rfl (by norm_num) X4 (by decide)
      exact this
  · refine ⟨⟨by positivity, ?_⟩, ?_⟩
    · have h := Real.sq_sqrt (show (0 : ℝ) ≤ 7565 by norm_num)
      push_cast
      linear_combination (29 / 3364 : ℝ) * h
    · have := period_of ((53 + √7565) / 58) [2, 2, 2, 2, 1, 1] 6 rfl (by norm_num) X5 (by decide)
      exact this
