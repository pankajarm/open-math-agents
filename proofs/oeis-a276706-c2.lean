import OMAStatements.S_oeis_a276706_c2
import Mathlib

/-!
Proof outline. For n ≥ 4, A249860(n) = lcm(n + 3, n - 3), and gcd(n + 3, n - 3) divides 6. If
n ≥ 8 and n is 2 or 4 modulo 6, the two numbers are coprime, so the value is (n + 3)(n - 3),
larger than every earlier value (`rec_good`). Otherwise 2 or 3 divides both, the value is at most
(n + 3)(n - 3)/2, and for n ≥ 12 one of the three preceding indices is 2 or 4 modulo 6 and has a
value at least as large (`rec_bad`). Indices below 12 are decided by computation. So the record
indices are 1, 2, 4, 5, 6, 7 and the n ≥ 8 that are 2 or 4 modulo 6 (`rec_iff`). Counting them
(`cnt`, `cnt10`) gives a(2t + 7) = 6t + 8 and a(2t + 8) = 6t + 10, from which the closed form,
the recurrence for n > 9 and the generating function follow.
-/

namespace OMA.P_oeis_a276706_c2
open OMA.S_oeis_a276706_c2 PowerSeries

/-- The record indices in closed form. -/
def Rc (m : ℕ) : Prop :=
  m = 1 ∨ m = 2 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ (8 ≤ m ∧ (m % 6 = 2 ∨ m % 6 = 4))

instance : DecidablePred Rc := fun m => by unfold Rc; infer_instance

lemma Lbig (n : ℕ) (h : 4 ≤ n) : L n = Nat.lcm (n + 3) (n - 3) := by
  unfold L
  have e : ((n : ℤ) - 3).natAbs = n - 3 := by omega
  rw [e]

lemma Lle (j : ℕ) (h : 4 ≤ j) : L j ≤ (j + 3) * (j - 3) := by
  rw [Lbig j h]
  exact Nat.le_of_dvd (Nat.mul_pos (by omega) (by omega)) (Nat.lcm_dvd_mul _ _)

lemma Lgood (n : ℕ) (h : 8 ≤ n) (hg : n % 6 = 2 ∨ n % 6 = 4) : L n = (n + 3) * (n - 3) := by
  rw [Lbig n (by omega)]
  apply Nat.Coprime.lcm_eq_mul
  have h6 : Nat.gcd (n + 3) (n - 3) ∣ 6 := by
    have h1 : Nat.gcd (n + 3) (n - 3) ∣ (n + 3) - (n - 3) :=
      Nat.dvd_sub (Nat.gcd_dvd_left (n + 3) (n - 3)) (Nat.gcd_dvd_right (n + 3) (n - 3))
    rwa [show n + 3 - (n - 3) = 6 by omega] at h1
  have h3 : Nat.gcd (n + 3) (n - 3) ∣ n - 3 := Nat.gcd_dvd_right _ _
  have hp : 0 < Nat.gcd (n + 3) (n - 3) := Nat.gcd_pos_of_pos_left _ (by omega)
  have hle : Nat.gcd (n + 3) (n - 3) ≤ 6 := Nat.le_of_dvd (by norm_num) h6
  unfold Nat.Coprime
  generalize Nat.gcd (n + 3) (n - 3) = g at *
  interval_cases g <;> omega

lemma Lbad (n : ℕ) (h : 9 ≤ n) (hb : ¬ (n % 6 = 2 ∨ n % 6 = 4)) :
    2 * L n ≤ (n + 3) * (n - 3) := by
  rw [Lbig n (by omega)]
  have hd : ∃ d, 2 ≤ d ∧ d ∣ n + 3 ∧ d ∣ n - 3 := by
    rcases (by omega : n % 2 = 1 ∨ n % 3 = 0) with h2 | h3
    · exact ⟨2, le_refl 2, by omega, by omega⟩
    · exact ⟨3, by norm_num, by omega, by omega⟩
  obtain ⟨d, hd2, hd1, hd3⟩ := hd
  have hg : d ∣ Nat.gcd (n + 3) (n - 3) := Nat.dvd_gcd hd1 hd3
  have hp : 0 < Nat.gcd (n + 3) (n - 3) := Nat.gcd_pos_of_pos_left _ (by omega)
  have h2 : 2 ≤ Nat.gcd (n + 3) (n - 3) := le_trans hd2 (Nat.le_of_dvd hp hg)
  calc 2 * Nat.lcm (n + 3) (n - 3) ≤ Nat.gcd (n + 3) (n - 3) * Nat.lcm (n + 3) (n - 3) :=
        Nat.mul_le_mul_right _ h2
    _ = (n + 3) * (n - 3) := Nat.gcd_mul_lcm _ _

lemma L1 : L 1 = 4 := by decide
lemma L2 : L 2 = 5 := by decide
lemma L3 : L 3 = 0 := by decide

lemma rec_good (n : ℕ) (h : 8 ≤ n) (hg : n % 6 = 2 ∨ n % 6 = 4) : IsRecord n := by
  have hL := Lgood n h hg
  have h55 : 11 * 5 ≤ (n + 3) * (n - 3) := Nat.mul_le_mul (by omega) (by omega)
  refine ⟨by omega, ?_, ?_⟩
  · rw [hL]
    omega
  · intro j hj h1
    rw [hL]
    rcases (by omega : j = 1 ∨ j = 2 ∨ j = 3 ∨ 4 ≤ j) with rfl | rfl | rfl | h4
    · rw [L1]
      omega
    · rw [L2]
      omega
    · rw [L3]
      omega
    · exact lt_of_le_of_lt (Lle j h4)
        (Nat.mul_lt_mul_of_lt_of_le (by omega) (by omega) (by omega))

lemma rec_bad (n : ℕ) (h : 12 ≤ n) (hb : ¬ (n % 6 = 2 ∨ n % 6 = 4)) : ¬ IsRecord n := by
  rintro ⟨-, -, hrec⟩
  obtain ⟨j, hj1, hj2, hjg⟩ : ∃ j, n - 3 ≤ j ∧ j < n ∧ (j % 6 = 2 ∨ j % 6 = 4) := by
    rcases (by omega : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 3 ∨ n % 6 = 5) with h | h | h | h
    · exact ⟨n - 2, by omega, by omega, by omega⟩
    · exact ⟨n - 3, by omega, by omega, by omega⟩
    · exact ⟨n - 1, by omega, by omega, by omega⟩
    · exact ⟨n - 1, by omega, by omega, by omega⟩
  have h1 := hrec j hj2 (by omega)
  rw [Lgood j (by omega) hjg] at h1
  have h2 := Lbad n (by omega) hb
  have h3 : n * (n - 6) ≤ (j + 3) * (j - 3) := Nat.mul_le_mul (by omega) (by omega)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 12 := ⟨n - 12, by omega⟩
  have e1 : m + 12 - 6 = m + 6 := by omega
  have e2 : m + 12 - 3 = m + 9 := by omega
  rw [e1] at h3
  rw [e2] at h2
  nlinarith [Nat.zero_le (m * m)]

lemma rec_iff (n : ℕ) : IsRecord n ↔ Rc n := by
  rcases Nat.lt_or_ge n 12 with h | h
  · interval_cases n <;> decide
  · by_cases hg : n % 6 = 2 ∨ n % 6 = 4
    · exact ⟨fun _ => by unfold Rc; omega, fun _ => rec_good n (by omega) hg⟩
    · exact ⟨fun hr => absurd hr (rec_bad n h hg), fun hc => by unfold Rc at hc; omega⟩

lemma nth_eq : Nat.nth IsRecord = Nat.nth Rc := by
  have e : IsRecord = Rc := funext fun n => propext (rec_iff n)
  rw [e]

lemma cnt (t : ℕ) : Nat.count Rc (6 * t + 8) = 2 * t + 6 := by
  induction t with
  | zero => decide
  | succ t ih =>
    have h0 : Rc (6 * t + 8) := by unfold Rc; omega
    have h1 : ¬ Rc (6 * t + 8 + 1) := by unfold Rc; omega
    have h2 : Rc (6 * t + 8 + 1 + 1) := by unfold Rc; omega
    have h3 : ¬ Rc (6 * t + 8 + 1 + 1 + 1) := by unfold Rc; omega
    have h4 : ¬ Rc (6 * t + 8 + 1 + 1 + 1 + 1) := by unfold Rc; omega
    have h5 : ¬ Rc (6 * t + 8 + 1 + 1 + 1 + 1 + 1) := by unfold Rc; omega
    rw [show 6 * (t + 1) + 8 = 6 * t + 8 + 1 + 1 + 1 + 1 + 1 + 1 by ring]
    rw [Nat.count_succ, Nat.count_succ, Nat.count_succ, Nat.count_succ, Nat.count_succ,
      Nat.count_succ, if_pos h0, if_neg h1, if_pos h2, if_neg h3, if_neg h4, if_neg h5, ih]
    ring

lemma cnt10 (t : ℕ) : Nat.count Rc (6 * t + 10) = 2 * t + 7 := by
  have h0 : Rc (6 * t + 8) := by unfold Rc; omega
  have h1 : ¬ Rc (6 * t + 8 + 1) := by unfold Rc; omega
  rw [show 6 * t + 10 = 6 * t + 8 + 1 + 1 by ring]
  rw [Nat.count_succ, Nat.count_succ, if_pos h0, if_neg h1, cnt]

lemma nthE (t : ℕ) : Nat.nth Rc (2 * t + 6) = 6 * t + 8 := by
  have h := Nat.nth_count (p := Rc) (n := 6 * t + 8) (by unfold Rc; omega)
  rwa [cnt] at h

lemma nthO (t : ℕ) : Nat.nth Rc (2 * t + 7) = 6 * t + 10 := by
  have h := Nat.nth_count (p := Rc) (n := 6 * t + 10) (by unfold Rc; omega)
  rwa [cnt10] at h

lemma nthS (k m : ℕ) (hm : Rc m) (hc : Nat.count Rc m = k) : Nat.nth Rc k = m := by
  rw [← hc]
  exact Nat.nth_count hm

lemma a1 : a 1 = 1 := by unfold a; rw [nth_eq]; exact nthS 0 1 (by decide) (by decide)
lemma a2 : a 2 = 2 := by unfold a; rw [nth_eq]; exact nthS 1 2 (by decide) (by decide)
lemma a3 : a 3 = 4 := by unfold a; rw [nth_eq]; exact nthS 2 4 (by decide) (by decide)
lemma a4 : a 4 = 5 := by unfold a; rw [nth_eq]; exact nthS 3 5 (by decide) (by decide)
lemma a5 : a 5 = 6 := by unfold a; rw [nth_eq]; exact nthS 4 6 (by decide) (by decide)
lemma a6 : a 6 = 7 := by unfold a; rw [nth_eq]; exact nthS 5 7 (by decide) (by decide)

lemma aE (t : ℕ) : a (2 * t + 7) = 6 * t + 8 := by
  unfold a
  rw [nth_eq, show 2 * t + 7 - 1 = 2 * t + 6 by omega, nthE]

lemma aO (t : ℕ) : a (2 * t + 8) = 6 * t + 10 := by
  unfold a
  rw [nth_eq, show 2 * t + 8 - 1 = 2 * t + 7 by omega, nthO]

lemma a7 : a 7 = 8 := aE 0
lemma a8 : a 8 = 10 := aO 0
lemma a9 : a 9 = 14 := aE 1

/-- The closed form for n ≥ 7. -/
lemma acf (n : ℕ) (h : 7 ≤ n) : (a n : ℤ) = if n % 2 = 1 then 3 * (n : ℤ) - 13 else 3 * n - 14 := by
  obtain ⟨t, rfl | rfl⟩ : ∃ t, n = 2 * t + 7 ∨ n = 2 * t + 8 := ⟨(n - 7) / 2, by omega⟩
  · rw [aE, if_pos (by omega)]
    push_cast
    ring
  · rw [aO, if_neg (by omega)]
    push_cast
    ring

/-- The coefficients of the series: 0 at index 0 and a(n) from index 1 on. -/
noncomputable def W (n : ℕ) : ℤ := if n = 0 then 0 else (a n : ℤ)

lemma Wa (n : ℕ) (h : 0 < n) : W n = a n := by
  unfold W
  rw [if_neg (by omega)]

lemma v0 : W 0 = 0 := by simp [W]
lemma v1 : W 1 = 1 := by simp [W, a1]
lemma v2 : W 2 = 2 := by simp [W, a2]
lemma v3 : W 3 = 4 := by simp [W, a3]
lemma v4 : W 4 = 5 := by simp [W, a4]
lemma v5 : W 5 = 6 := by simp [W, a5]
lemma v6 : W 6 = 7 := by simp [W, a6]
lemma v7 : W 7 = 8 := by simp [W, a7]
lemma v8 : W 8 = 10 := by simp [W, a8]
lemma v9 : W 9 = 14 := by simp [W, a9]

lemma recA : ∀ n : ℕ, 9 < n → (a n : ℤ) = a (n - 1) + a (n - 2) - a (n - 3) := by
  intro n hn
  rw [acf n (by omega), acf (n - 1) (by omega), acf (n - 2) (by omega), acf (n - 3) (by omega)]
  split_ifs <;> omega

lemma recW : ∀ n : ℕ, 9 < n → W n = W (n - 1) + W (n - 2) - W (n - 3) := by
  intro n hn
  rw [Wa n (by omega), Wa (n - 1) (by omega), Wa (n - 2) (by omega), Wa (n - 3) (by omega)]
  exact recA n hn

lemma closed : ∀ n : ℕ, 6 < n → 2 * (a n : ℤ) = 6 * n - 27 - (-1) ^ n := by
  intro n hn
  rw [acf n (by omega)]
  rcases Nat.even_or_odd n with he | ho
  · rw [Even.neg_one_pow he, if_neg (by have := Nat.even_iff.1 he; omega)]
    ring
  · rw [Odd.neg_one_pow ho, if_pos (Nat.odd_iff.1 ho)]
    ring

theorem main' :
    (∀ n : ℕ, 9 < n → (a n : ℤ) = a (n - 1) + a (n - 2) - a (n - 3)) ∧
    (∀ n : ℕ, 6 < n → 2 * (a n : ℤ) = 6 * n - 27 - (-1) ^ n) ∧
    mk (fun n => if n = 0 then 0 else (a n : ℤ)) * ((1 - X) ^ 2 * (1 + X)) =
      (X * (1 + X + X ^ 2 - X ^ 4 + X ^ 7 + 3 * X ^ 8) : PowerSeries ℤ) := by
  refine ⟨recA, closed, ?_⟩
  have hD : (((1 - X) ^ 2 * (1 + X)) : PowerSeries ℤ)
      = C (1 : ℤ) * X ^ 0 - C (1 : ℤ) * X ^ 1 - C (1 : ℤ) * X ^ 2 + C (1 : ℤ) * X ^ 3 := by
    simp only [map_one, map_ofNat]; ring
  have hN : (X * (1 + X + X ^ 2 - X ^ 4 + X ^ 7 + 3 * X ^ 8) : PowerSeries ℤ)
      = C (1 : ℤ) * X ^ 1 + C (1 : ℤ) * X ^ 2 + C (1 : ℤ) * X ^ 3 - C (1 : ℤ) * X ^ 5 + C (1 : ℤ) * X ^ 8 + C (3 : ℤ) * X ^ 9 := by
    simp only [map_one, map_ofNat]; ring
  obtain ⟨z, hz⟩ : ∃ z : ℕ → ℤ, ∀ n, z n = W n := ⟨_, fun _ => rfl⟩
  have hfun : (fun n => if n = 0 then 0 else (a n : ℤ)) = z := funext fun n => (hz n).symm
  have w0 : z 0 = 0 := (hz 0).trans v0
  have w1 : z 1 = 1 := (hz 1).trans v1
  have w2 : z 2 = 2 := (hz 2).trans v2
  have w3 : z 3 = 4 := (hz 3).trans v3
  have w4 : z 4 = 5 := (hz 4).trans v4
  have w5 : z 5 = 6 := (hz 5).trans v5
  have w6 : z 6 = 7 := (hz 6).trans v6
  have w7 : z 7 = 8 := (hz 7).trans v7
  have w8 : z 8 = 10 := (hz 8).trans v8
  have w9 : z 9 = 14 := (hz 9).trans v9
  rw [hfun, hD, hN]
  simp only [mul_add, mul_sub]
  simp only [← mul_assoc, mul_comm (PowerSeries.mk _) (C _)]
  simp only [mul_assoc]
  ext n
  simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_mk, coeff_C]
  rcases Nat.lt_or_ge n 10 with hn | hn
  · interval_cases n <;> simp [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9]
  · have hr := recW n (by omega)
    rw [← hz n, ← hz (n - 1), ← hz (n - 2), ← hz (n - 3)] at hr
    have i1 : 1 ≤ n := by omega
    have i2 : 2 ≤ n := by omega
    have i3 : 3 ≤ n := by omega
    have j1 : n - 1 ≠ 0 := by omega
    have j2 : n - 2 ≠ 0 := by omega
    have j3 : n - 3 ≠ 0 := by omega
    have j5 : n - 5 ≠ 0 := by omega
    have j8 : n - 8 ≠ 0 := by omega
    have j9 : n - 9 ≠ 0 := by omega
    simp [i1, i2, i3, j1, j2, j3, j5, j8, j9]
    linarith

end OMA.P_oeis_a276706_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a276706_c2.main :=
  OMA.P_oeis_a276706_c2.main'
