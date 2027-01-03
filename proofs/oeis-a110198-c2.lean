import OMAStatements.S_oeis_a110198_c2
import Mathlib

/-!
# Proof of A110198 (Corrected Edition)

Credits: @pankajarm (corrected edition oeis-a110198-c2), extending @vivanpoddar (parent
statement PR 17507), @pattie7703 (first proof PR 19641), @PrimordialAA (shorter proof on
main), @romechenko (shorter proof PR 47578), @kristianstoyl (shorter proof PR 56863),
@jacksundaynature (shorter proof PR 130645), @vavo (shorter proof PR 204178), and
@mikkolaaks0 (current proof on main, whose parent ODE recurrence is adapted in Part 1).
-/

namespace A110198C2Proof

open PowerSeries Finset
open OMA.S_oeis_a110198_c2

/-! ### Part 1: Parent ODE recurrence (adapted from @mikkolaaks0 / @vavo) -/

private lemma hS_sq : S ^ 2 = R := by
  rw [sq, S, ← coe_substAlgHom (.of_constantCoeff_zero' (by simp [R])),
    ← map_mul, ← binomialSeries_add, show (1 / 2 + 1 / 2 : ℚ) = (1 : ℕ) by norm_num,
    binomialSeries_nat, pow_one, map_add, map_one, substAlgHom_X]
  ring

private theorem parent_rec : ∀ n : ℕ, 5 ≤ n →
    (n : ℚ) * a n + (-3 * (n : ℚ) + 1) * a (n - 1) + (n : ℚ) * a (n - 2)
      + (-(n : ℚ) + 2) * a (n - 3) + (3 * (n : ℚ) - 5) * a (n - 4)
      + (-(n : ℚ) + 2) * a (n - 5) = 0 := by
  intro n hn
  obtain ⟨m, rfl⟩ := le_iff_exists_add'.1 hn
  have hS := hS_sq
  unfold a
  generalize hd : (_ * _⁻¹ : ℚ⟦X⟧) = G
  have hG := (PowerSeries.eq_mul_inv_iff_mul_eq (by simp [← map_ofNat C])).1 hd.symm
  have h1 := congrArg (d⁄dX ℚ) hS
  have h2 := congrArg (d⁄dX ℚ) hG
  simp [R, ← map_ofNat C] at h1 h2
  simp only [map_ofNat] at h1 h2
  have key :
      (2 - 6 * X + 2 * X ^ 2 - 2 * X ^ 3 + 6 * X ^ 4 - 2 * X ^ 5) * (X * d⁄dX ℚ G) + (-4 * X
        + 4 * X ^ 2 - 2 * X ^ 3 + 14 * X ^ 4 - 6 * X ^ 5) * G = 0 := by
    refine mul_left_cancel₀ (a := R) (ne_of_apply_ne constantCoeff (by simp [R])) ?_
    linear_combination (norm := (simp only [R]; ring))
        X * (2 * R * h2 - (-2 - 2 * X - 6 * X ^ 2 + 4 * X ^ 3) * hG +
          S * h1 - 2 * (d⁄dX ℚ S) * hS)
  have t (i : ℕ) : coeff i (X * d⁄dX ℚ G) = i * coeff i G := by
    cases i <;> simp [coeff_derivative, mul_comm]
  have h := congrArg (coeff (m + 5)) key
  simp [← map_ofNat C, add_mul, sub_mul, mul_assoc, coeff_C_mul, t, coeff_X_pow_mul'] at h ⊢
  linear_combination h / 2

/-! ### Part 2: Creative telescoping for `b(m) = Sum_{k=0..m/2} C(m - k, k)^2` -/

private def b (m : ℕ) : ℕ :=
  ∑ k ∈ range (m / 2 + 1), (Nat.choose (m - k) k) ^ 2

private lemma aAnti_eq_sum_b (n : ℕ) : aAnti n = ∑ m ∈ range (n + 1), b m := by
  induction n with
  | zero => simp [aAnti, T110197, b]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    unfold aAnti T110197 b
    have hsplit : ∀ k ∈ range ((n + 1) / 2 + 1),
        (∑ i ∈ range ((n + 1) - k - k + 1), (Nat.choose (i + k) k) ^ 2) =
        (if k ≤ n / 2 then ∑ i ∈ range (n - k - k + 1), (Nat.choose (i + k) k) ^ 2 else 0) +
        (Nat.choose (n + 1 - k) k) ^ 2 := by
      intro k hk
      have hk_le : 2 * k ≤ n + 1 := by
        have := mem_range.mp hk
        omega
      by_cases hkn : k ≤ n / 2
      · rw [if_pos hkn, show (n + 1) - k - k + 1 = (n - k - k + 1) + 1 by omega,
          Finset.sum_range_succ]
        congr 3
        omega
      · rw [if_neg hkn, zero_add]
        have h2k : 2 * k = n + 1 := by omega
        rw [show (n + 1) - k - k + 1 = 1 by omega, Finset.sum_range_one]
        congr 2
        omega
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
    congr 1
    ext k
    simp only [mem_filter, mem_range]
    omega

private def tQ (m k : ℕ) : ℚ :=
  ((Nat.choose (m - k) k : ℕ) : ℚ) ^ 2

private def Pcert (m k : ℚ) : ℚ :=
  7 * k ^ 4 * m - 20 * k ^ 4 - 2 * k ^ 3 * m ^ 2 - 2 * k ^ 3 * m + 24 * k ^ 3
    - 13 * k ^ 2 * m ^ 3 + 77 * k ^ 2 * m ^ 2 - 141 * k ^ 2 * m + 72 * k ^ 2
    + 12 * k * m ^ 4 - 76 * k * m ^ 3 + 162 * k * m ^ 2 - 132 * k * m + 32 * k
    - 3 * m ^ 5 + 21 * m ^ 4 - 52 * m ^ 3 + 54 * m ^ 2 - 20 * m

private def Gcert (m k : ℕ) : ℚ :=
  if k = 0 ∨ m < 2 * k then 0
  else Pcert (m : ℚ) (k : ℚ) * ((k : ℚ) ^ 2) * tQ m k /
    ((((m : ℚ) - (k : ℚ)) * ((m : ℚ) - (k : ℚ) - 1) * ((m : ℚ) - (k : ℚ) - 2)) ^ 2)

private lemma choose_step_top (a b : ℕ) (h : b ≤ a) :
    ((Nat.choose (a + 1) b : ℕ) : ℚ) * ((a + 1 - b : ℕ) : ℚ) =
      ((a + 1 : ℕ) : ℚ) * ((Nat.choose a b : ℕ) : ℚ) := by
  have hnat : Nat.choose (a + 1) b * (a + 1 - b) = (a + 1) * Nat.choose a b := by
    have h2 : Nat.choose (a + 1) b * (a + 1 - b) = Nat.choose a b * (a + 1) := by
      have := Nat.add_one_mul_choose_eq a (a - b)
      have hsym1 : Nat.choose a (a - b) = Nat.choose a b := Nat.choose_symm h
      have hsym2 : Nat.choose (a + 1) (a - b + 1) = Nat.choose (a + 1) b := by
        rw [show a - b + 1 = a + 1 - b by omega]
        exact Nat.choose_symm (by omega)
      rw [hsym1, hsym2, show a - b + 1 = a + 1 - b by omega] at this
      linarith
    linarith
  exact_mod_cast hnat

private lemma choose_prev_ratio (n k : ℕ) (hn : 1 ≤ n) :
    ((Nat.choose (n - 1) k : ℕ) : ℚ) * (n : ℚ) =
      ((n : ℚ) - (k : ℚ)) * ((Nat.choose n k : ℕ) : ℚ) := by
  by_cases hkn : k ≤ n - 1
  · have h := choose_step_top (n - 1) k hkn
    rw [show n - 1 + 1 = n by omega] at h
    have hsub : ((n - k : ℕ) : ℚ) = (n : ℚ) - (k : ℚ) := by
      rw [Nat.cast_sub (by omega)]
    rw [hsub] at h
    linarith
  · by_cases hkeq : k = n
    · subst hkeq
      rw [Nat.choose_eq_zero_of_lt (by omega)]
      simp
    · rw [Nat.choose_eq_zero_of_lt (by omega : n - 1 < k),
        Nat.choose_eq_zero_of_lt (by omega : n < k)]
      simp

private lemma choose_succ_bot (a k : ℕ) (ha : 1 ≤ a) :
    ((Nat.choose (a - 1) (k + 1) : ℕ) : ℚ) * ((k + 1 : ℕ) : ℚ) * (a : ℚ) =
      ((a : ℚ) - (k : ℚ)) * ((a : ℚ) - (k : ℚ) - 1) * ((Nat.choose a k : ℕ) : ℚ) := by
  by_cases hka : k + 1 ≤ a - 1
  · have h1 := Nat.add_one_mul_choose_eq (a - 1) k
    have h2 : ((Nat.choose (a - 1) (k + 1) : ℕ) : ℚ) * ((k + 1 : ℕ) : ℚ) =
        (((a - 1 - k : ℕ) : ℚ)) * ((Nat.choose (a - 1) k : ℕ) : ℚ) := by
      have hnat : Nat.choose (a - 1) (k + 1) * (k + 1) = (a - 1 - k) * Nat.choose (a - 1) k := by
        have := Nat.choose_succ_right_eq (a - 1) k
        linarith
      exact_mod_cast hnat
    have h3 := choose_prev_ratio a k ha
    have hsub : ((a - 1 - k : ℕ) : ℚ) = (a : ℚ) - (k : ℚ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub ha]; push_cast; ring
    rw [hsub] at h2
    linear_combination (a : ℚ) * h2 + ((a : ℚ) - (k : ℚ) - 1) * h3
  · have hz : Nat.choose (a - 1) (k + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [hz]
    by_cases h1 : k = a - 1
    · subst h1
      have : ((a - 1 : ℕ) : ℚ) = (a : ℚ) - 1 := by rw [Nat.cast_sub ha]; push_cast; ring
      rw [this]; ring
    · by_cases h2 : k = a
      · subst h2; simp
      · rw [Nat.choose_eq_zero_of_lt (by omega : a < k)]; simp

private lemma zeilberger_step (m k : ℕ) (hm : 5 ≤ m) :
    (m : ℚ) * tQ m k - (2 * (m : ℚ) - 1) * tQ (m - 1) k - ((m : ℚ) - 1) * tQ (m - 2) k
      - (2 * (m : ℚ) - 3) * tQ (m - 3) k + ((m : ℚ) - 2) * tQ (m - 4) k =
    Gcert m (k + 1) - Gcert m k := by
  by_cases h2k : m < 2 * k
  · have ht0 : tQ m k = 0 := by unfold tQ; rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
    have ht1 : tQ (m - 1) k = 0 := by unfold tQ; rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
    have ht2 : tQ (m - 2) k = 0 := by unfold tQ; rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
    have ht3 : tQ (m - 3) k = 0 := by unfold tQ; rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
    have ht4 : tQ (m - 4) k = 0 := by unfold tQ; rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
    have hg0 : Gcert m k = 0 := by unfold Gcert; rw [if_pos (Or.inr h2k)]
    have hg1 : Gcert m (k + 1) = 0 := by unfold Gcert; rw [if_pos (Or.inr (by omega))]
    rw [ht0, ht1, ht2, ht3, ht4, hg0, hg1]; ring
  · have hk_le : 2 * k ≤ m := by omega
    have hmk_ge : 3 ≤ m - k := by omega
    by_cases ha3 : m - k = 3
    · rcases (show (m = 5 ∧ k = 2) ∨ (m = 6 ∧ k = 3) by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        norm_num [tQ, Gcert, Pcert, Nat.choose]
    · have ha4 : 4 ≤ m - k := by omega
      set a := m - k with ha_def
      have haR : (a : ℚ) = (m : ℚ) - (k : ℚ) := by rw [ha_def, Nat.cast_sub (by omega)]
      have hden0 : (a : ℚ) ≠ 0 := by positivity
      have hden1 : (a : ℚ) - 1 ≠ 0 := by
        have : (4 : ℚ) ≤ (a : ℚ) := by exact_mod_cast ha4
        linarith
      have hden2 : (a : ℚ) - 2 ≠ 0 := by
        have : (4 : ℚ) ≤ (a : ℚ) := by exact_mod_cast ha4
        linarith
      have hden3 : (a : ℚ) - 3 ≠ 0 := by
        have : (4 : ℚ) ≤ (a : ℚ) := by exact_mod_cast ha4
        linarith
      have hr1 : ((Nat.choose (a - 1) k : ℕ) : ℚ) =
          ((a : ℚ) - (k : ℚ)) / (a : ℚ) * ((Nat.choose a k : ℕ) : ℚ) := by
        have h := choose_prev_ratio a k (by omega)
        field_simp
        linarith
      have hr2 : ((Nat.choose (a - 2) k : ℕ) : ℚ) =
          ((a : ℚ) - (k : ℚ)) * ((a : ℚ) - (k : ℚ) - 1) / ((a : ℚ) * ((a : ℚ) - 1)) *
            ((Nat.choose a k : ℕ) : ℚ) := by
        have h := choose_prev_ratio (a - 1) k (by omega)
        rw [show a - 1 - 1 = a - 2 by omega, Nat.cast_sub (by omega : 1 ≤ a), hr1] at h
        push_cast at h
        field_simp at h ⊢
        linarith
      have hr3 : ((Nat.choose (a - 3) k : ℕ) : ℚ) =
          ((a : ℚ) - (k : ℚ)) * ((a : ℚ) - (k : ℚ) - 1) * ((a : ℚ) - (k : ℚ) - 2) /
            ((a : ℚ) * ((a : ℚ) - 1) * ((a : ℚ) - 2)) * ((Nat.choose a k : ℕ) : ℚ) := by
        have h := choose_prev_ratio (a - 2) k (by omega)
        rw [show a - 2 - 1 = a - 3 by omega, Nat.cast_sub (by omega : 2 ≤ a), hr2] at h
        push_cast at h
        field_simp at h ⊢
        linarith
      have hr4 : ((Nat.choose (a - 4) k : ℕ) : ℚ) =
          ((a : ℚ) - (k : ℚ)) * ((a : ℚ) - (k : ℚ) - 1) * ((a : ℚ) - (k : ℚ) - 2) *
            ((a : ℚ) - (k : ℚ) - 3) /
            ((a : ℚ) * ((a : ℚ) - 1) * ((a : ℚ) - 2) * ((a : ℚ) - 3)) *
            ((Nat.choose a k : ℕ) : ℚ) := by
        have h := choose_prev_ratio (a - 3) k (by omega)
        rw [show a - 3 - 1 = a - 4 by omega, Nat.cast_sub (by omega : 3 ≤ a), hr3] at h
        push_cast at h
        field_simp at h ⊢
        linarith
      have ht1 : tQ (m - 1) k = (((a : ℚ) - (k : ℚ)) / (a : ℚ)) ^ 2 * tQ m k := by
        unfold tQ; rw [show m - 1 - k = a - 1 by omega, ← ha_def, hr1]; ring
      have ht2 : tQ (m - 2) k =
          (((a : ℚ) - (k : ℚ)) * ((a : ℚ) - (k : ℚ) - 1) / ((a : ℚ) * ((a : ℚ) - 1))) ^ 2 *
            tQ m k := by
        unfold tQ; rw [show m - 2 - k = a - 2 by omega, ← ha_def, hr2]; ring
      have ht3 : tQ (m - 3) k =
          (((a : ℚ) - (k : ℚ)) * ((a : ℚ) - (k : ℚ) - 1) * ((a : ℚ) - (k : ℚ) - 2) /
            ((a : ℚ) * ((a : ℚ) - 1) * ((a : ℚ) - 2))) ^ 2 * tQ m k := by
        unfold tQ; rw [show m - 3 - k = a - 3 by omega, ← ha_def, hr3]; ring
      have ht4 : tQ (m - 4) k =
          (((a : ℚ) - (k : ℚ)) * ((a : ℚ) - (k : ℚ) - 1) * ((a : ℚ) - (k : ℚ) - 2) *
            ((a : ℚ) - (k : ℚ) - 3) /
            ((a : ℚ) * ((a : ℚ) - 1) * ((a : ℚ) - 2) * ((a : ℚ) - 3))) ^ 2 * tQ m k := by
        unfold tQ; rw [show m - 4 - k = a - 4 by omega, ← ha_def, hr4]; ring
      have hgk : Gcert m k =
          Pcert (m : ℚ) (k : ℚ) * ((k : ℚ) ^ 2) * tQ m k /
            (((a : ℚ) * ((a : ℚ) - 1) * ((a : ℚ) - 2)) ^ 2) := by
        unfold Gcert
        rw [← haR]
        split_ifs with hif
        · rcases hif with rfl | hgt
          · simp
          · omega
        · rfl
      have hgk1 : Gcert m (k + 1) =
          Pcert (m : ℚ) ((k : ℚ) + 1) * (((a : ℚ) - (k : ℚ)) * ((a : ℚ) - (k : ℚ) - 1)) ^ 2 *
            tQ m k / (((a : ℚ) * ((a : ℚ) - 1) * ((a : ℚ) - 2) * ((a : ℚ) - 3)) ^ 2) := by
        unfold Gcert
        by_cases hgt : m < 2 * (k + 1)
        · rw [if_pos (Or.inr hgt)]
          have h0 : ((a : ℚ) - (k : ℚ)) * ((a : ℚ) - (k : ℚ) - 1) = 0 := by
            rcases (show m = 2 * k ∨ m = 2 * k + 1 by omega) with hm0 | hm1
            · have : (a : ℚ) = (k : ℚ) := by rw [ha_def]; exact_mod_cast (by omega : m - k = k)
              rw [this]; ring
            · have : (a : ℚ) = (k : ℚ) + 1 := by
                rw [ha_def]; exact_mod_cast (by omega : m - k = k + 1)
              rw [this]; ring
          rw [h0]; simp
        · rw [if_neg (by omega)]
          have hbot := choose_succ_bot a k (by omega)
          have hdenk : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
          have ht_next : ((k + 1 : ℕ) : ℚ) ^ 2 * tQ m (k + 1) =
              (((a : ℚ) - (k : ℚ)) * ((a : ℚ) - (k : ℚ) - 1) / (a : ℚ)) ^ 2 * tQ m k := by
            unfold tQ
            rw [show m - (k + 1) = a - 1 by omega, ← ha_def]
            have hsq : (((Nat.choose (a - 1) (k + 1) : ℕ) : ℚ) * ((k + 1 : ℕ) : ℚ) * (a : ℚ)) ^ 2 =
                (((a : ℚ) - (k : ℚ)) * ((a : ℚ) - (k : ℚ) - 1) * ((Nat.choose a k : ℕ) : ℚ)) ^ 2 := by
              rw [hbot]
            field_simp
            linear_combination hsq
          have hmk1 : (m : ℚ) - ((k + 1 : ℕ) : ℚ) = (a : ℚ) - 1 := by
            push_cast; linarith [haR]
          have hmk2 : (a : ℚ) - 1 - 1 = (a : ℚ) - 2 := by ring
          have hmk3 : (a : ℚ) - 1 - 2 = (a : ℚ) - 3 := by ring
          rw [hmk1, hmk2, hmk3]
          have hnum : Pcert (m : ℚ) ((k + 1 : ℕ) : ℚ) * ((k + 1 : ℕ) : ℚ) ^ 2 * tQ m (k + 1) =
              Pcert (m : ℚ) ((k : ℚ) + 1) * (((k + 1 : ℕ) : ℚ) ^ 2 * tQ m (k + 1)) := by
            push_cast; ring
          rw [hnum, ht_next]
          field_simp
      rw [ht1, ht2, ht3, ht4, hgk, hgk1]
      have hm_eq : (m : ℚ) = (a : ℚ) + (k : ℚ) := by linarith [haR]
      rw [hm_eq]
      unfold Pcert
      field_simp
      ring

private lemma b_eq_sum_tQ (m N : ℕ) (hN : m / 2 + 1 ≤ N) :
    (b m : ℚ) = ∑ k ∈ range N, tQ m k := by
  unfold b tQ
  push_cast
  refine Finset.sum_subset (range_subset_range.2 hN) fun k _ hk => ?_
  have hgt : m / 2 + 1 ≤ k := by
    have := mem_range.not.mp hk; omega
  rw [Nat.choose_eq_zero_of_lt (by omega)]; simp

private lemma b_rec (m : ℕ) (hm : 5 ≤ m) :
    (m : ℚ) * (b m : ℚ) - (2 * (m : ℚ) - 1) * (b (m - 1) : ℚ) - ((m : ℚ) - 1) * (b (m - 2) : ℚ)
      - (2 * (m : ℚ) - 3) * (b (m - 3) : ℚ) + ((m : ℚ) - 2) * (b (m - 4) : ℚ) = 0 := by
  rw [b_eq_sum_tQ m (m + 1) (by omega),
    b_eq_sum_tQ (m - 1) (m + 1) (by omega),
    b_eq_sum_tQ (m - 2) (m + 1) (by omega),
    b_eq_sum_tQ (m - 3) (m + 1) (by omega),
    b_eq_sum_tQ (m - 4) (m + 1) (by omega)]
  have hsum : (m : ℚ) * ∑ k ∈ range (m + 1), tQ m k
      - (2 * (m : ℚ) - 1) * ∑ k ∈ range (m + 1), tQ (m - 1) k
      - ((m : ℚ) - 1) * ∑ k ∈ range (m + 1), tQ (m - 2) k
      - (2 * (m : ℚ) - 3) * ∑ k ∈ range (m + 1), tQ (m - 3) k
      + ((m : ℚ) - 2) * ∑ k ∈ range (m + 1), tQ (m - 4) k =
      ∑ k ∈ range (m + 1), (Gcert m (k + 1) - Gcert m k) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => zeilberger_step m k hm
  rw [hsum, Finset.sum_range_sub (Gcert m) (m + 1)]
  have hg0 : Gcert m 0 = 0 := by unfold Gcert; simp
  have hgm : Gcert m (m + 1) = 0 := by unfold Gcert; rw [if_pos (Or.inr (by omega))]
  rw [hg0, hgm, sub_self]

/-! ### Part 3: Generating function identity `R * B^2 = 1` and bridge `aAnti = a` -/

private noncomputable def Bser : PowerSeries ℚ :=
  PowerSeries.mk (fun m => (b m : ℚ))

private lemma b_vals : b 0 = 1 ∧ b 1 = 1 ∧ b 2 = 2 ∧ b 3 = 5 ∧ b 4 = 11 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide

private lemma Bser_ode : 2 * R * d⁄dX ℚ Bser + d⁄dX ℚ R * Bser = 0 := by
  ext n
  have hR' : d⁄dX ℚ R = -2 - 2 * X - 6 * X ^ 2 + 4 * X ^ 3 := by
    unfold R
    simp [← map_ofNat C]
    simp only [map_ofNat]
    ring
  have hcoeff_B (k : ℕ) : coeff k Bser = (b k : ℚ) := by
    simp [Bser]
  have hcoeff_dB (k : ℕ) : coeff k (d⁄dX ℚ Bser) = ((k + 1 : ℕ) : ℚ) * (b (k + 1) : ℚ) := by
    rw [coeff_derivative, hcoeff_B]
    push_cast
    ring
  have hexp : 2 * R * d⁄dX ℚ Bser + d⁄dX ℚ R * Bser =
      C 2 * d⁄dX ℚ Bser - C 4 * (X * d⁄dX ℚ Bser) - C 2 * (X ^ 2 * d⁄dX ℚ Bser)
        - C 4 * (X ^ 3 * d⁄dX ℚ Bser) + C 2 * (X ^ 4 * d⁄dX ℚ Bser)
        - C 2 * Bser - C 2 * (X * Bser) - C 6 * (X ^ 2 * Bser) + C 4 * (X ^ 3 * Bser) := by
    rw [hR', R]
    simp only [map_ofNat]
    ring
  rw [hexp, map_zero]
  simp only [map_add, map_sub, coeff_C_mul]
  rcases n with _ | _ | _ | _ | k
  · simp [hcoeff_B, hcoeff_dB, b_vals]
  · simp [hcoeff_B, hcoeff_dB, coeff_succ_X_mul, coeff_X_pow_mul', b_vals]; norm_num
  · simp [hcoeff_B, hcoeff_dB, coeff_succ_X_mul, coeff_X_pow_mul', b_vals]; norm_num
  · simp [hcoeff_B, hcoeff_dB, coeff_succ_X_mul, coeff_X_pow_mul', b_vals]; norm_num
  · have hrec := b_rec (k + 5) (by omega)
    simp only [show k + 5 - 1 = k + 4 by omega, show k + 5 - 2 = k + 3 by omega,
      show k + 5 - 3 = k + 2 by omega, show k + 5 - 4 = k + 1 by omega] at hrec
    simp only [coeff_succ_X_mul, coeff_X_pow_mul',
      show (2 : ℕ) ≤ k + 4 by omega, show (3 : ℕ) ≤ k + 4 by omega,
      show (4 : ℕ) ≤ k + 4 by omega, ↓reduceIte,
      show k + 4 - 2 = k + 2 by omega, show k + 4 - 3 = k + 1 by omega,
      show k + 4 - 4 = k by omega, hcoeff_B, hcoeff_dB]
    push_cast at hrec ⊢
    linear_combination 2 * hrec

private lemma powerSeries_eq_of_deriv_eq_zero (F : PowerSeries ℚ)
    (hd : d⁄dX ℚ F = 0) (h0 : constantCoeff F = 1) : F = 1 := by
  ext n
  cases n with
  | zero => simpa [coeff_zero_eq_constantCoeff] using h0
  | succ n =>
    have h := congrArg (coeff n) hd
    rw [coeff_derivative, map_zero] at h
    have hn : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    have hz : coeff (n + 1) F = 0 := by
      have : coeff (n + 1) F * ((n + 1 : ℕ) : ℚ) = 0 := by simpa using h
      exact (mul_eq_zero.mp this).resolve_right hn
    simpa [coeff_one] using hz

private lemma R_mul_Bser_sq : R * Bser ^ 2 = 1 := by
  apply powerSeries_eq_of_deriv_eq_zero
  · have h : d⁄dX ℚ (R * Bser ^ 2) = Bser * (2 * R * d⁄dX ℚ Bser + d⁄dX ℚ R * Bser) := by
      simp only [sq, Derivation.leibniz, smul_eq_mul]
      ring
    rw [h, Bser_ode, mul_zero]
  · simp [R, Bser, b_vals]

private lemma S_mul_Bser : S * Bser = 1 := by
  have hsq : (S * Bser - 1) * (S * Bser + 1) = 0 := by
    calc (S * Bser - 1) * (S * Bser + 1)
        = S ^ 2 * Bser ^ 2 - 1 := by ring
      _ = R * Bser ^ 2 - 1 := by rw [hS_sq]
      _ = 0 := by rw [R_mul_Bser_sq, sub_self]
  have hS0 : constantCoeff S = 1 := by
    rw [S]
    change MvPowerSeries.constantCoeff (PowerSeries.subst (R - 1) (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ))) = 1
    rw [PowerSeries.constantCoeff_subst (.of_constantCoeff_zero' (by simp [R]))]
    have hR0 : MvPowerSeries.constantCoeff R = 1 := by
      change constantCoeff R = 1; simp [R]
    simp only [PowerSeries.binomialSeries, PowerSeries.coeff_mk]
    rw [finsum_eq_single _ 0 (fun d hd => by simp [hR0, hd])]
    simp
  have hne : S * Bser + 1 ≠ 0 := by
    intro h
    have h0 := congrArg constantCoeff h
    simp [hS0, Bser, b_vals] at h0
  exact sub_eq_zero.mp ((mul_eq_zero.mp hsq).resolve_right hne)

private noncomputable def Aser : PowerSeries ℚ :=
  PowerSeries.mk (fun n => (aAnti n : ℚ))

private lemma one_sub_X_mul_Aser : (1 - X) * Aser = Bser := by
  ext n
  rw [sub_mul, one_mul, map_sub]
  cases n with
  | zero => simp [Aser, Bser, aAnti_eq_sum_b]
  | succ n =>
    simp only [Aser, Bser, coeff_mk, coeff_succ_X_mul, aAnti_eq_sum_b, Finset.sum_range_succ,
      Nat.cast_add]
    ring

private theorem aAnti_gf :
    PowerSeries.mk (fun n => (aAnti n : ℚ)) *
      (1 - 3 * X + X ^ 2 - X ^ 3 + 3 * X ^ 4 - X ^ 5) = S := by
  change Aser * (1 - 3 * X + X ^ 2 - X ^ 3 + 3 * X ^ 4 - X ^ 5) = S
  have hfac : (1 - 3 * X + X ^ 2 - X ^ 3 + 3 * X ^ 4 - X ^ 5 : PowerSeries ℚ) = (1 - X) * R := by
    unfold R; ring
  calc Aser * (1 - 3 * X + X ^ 2 - X ^ 3 + 3 * X ^ 4 - X ^ 5)
      = ((1 - X) * Aser) * R := by rw [hfac]; ring
    _ = Bser * R := by rw [one_sub_X_mul_Aser]
    _ = Bser * S ^ 2 := by rw [hS_sq]
    _ = (S * Bser) * S := by ring
    _ = S := by rw [S_mul_Bser, one_mul]

private theorem aAnti_eq_a (n : ℕ) : (aAnti n : ℚ) = a n := by
  have hgf : PowerSeries.mk (fun m => (aAnti m : ℚ)) =
      S * (1 - 3 * X + X ^ 2 - X ^ 3 + 3 * X ^ 4 - X ^ 5 : PowerSeries ℚ)⁻¹ := by
    rw [PowerSeries.eq_mul_inv_iff_mul_eq (by simp [← map_ofNat C])]
    exact aAnti_gf
  unfold a
  rw [← hgf, coeff_mk]

private theorem aAnti_rec (n : ℕ) (hn : 5 ≤ n) :
    (n : ℤ) * (aAnti n : ℤ) + (-3 * (n : ℤ) + 1) * (aAnti (n - 1) : ℤ)
      + (n : ℤ) * (aAnti (n - 2) : ℤ) + (-(n : ℤ) + 2) * (aAnti (n - 3) : ℤ)
      + (3 * (n : ℤ) - 5) * (aAnti (n - 4) : ℤ)
      + (-(n : ℤ) + 2) * (aAnti (n - 5) : ℤ) = 0 := by
  have h := parent_rec n hn
  simp only [← aAnti_eq_a] at h
  exact_mod_cast h

end A110198C2Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a110198_c2.main :=
  ⟨A110198C2Proof.parent_rec, A110198C2Proof.aAnti_eq_a,
   A110198C2Proof.aAnti_rec, A110198C2Proof.aAnti_gf⟩

