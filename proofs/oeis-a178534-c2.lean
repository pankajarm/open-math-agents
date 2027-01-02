import OMAStatements.S_oeis_a178534_c2
import Mathlib

/-! Proof of oeis-a178534-c2. Part (i) is the proof on upstream main (batch shortening PR #402713 by
@Ixionnyu, after PR #27517 by @AlfredMelson and the shorter proofs of PR #46257 and PR #251727), copied
with renamed namespaces. Part (ii), Mathar's bivariate g.f.: the i-th term (x y)^i/(1-x^i) has only the
y^i coefficient x^i/(1-x^i), so the sum (in the coefficientwise topology) is the series in y with these
coefficients. Multiplying by 1-x^k shows x^k/(1-x^k) = Sum_{k ∣ n, n ≥ 1} x^n, the y^k row of
A051731(x,y). Part (i), cast to ℚ and divided by (1-x-x^2)(1-x^k), gives the y^k row of the full g.f.
-/

open Finset PowerSeries OMA.S_oeis_a178534_c2

namespace MatharA178534C2

lemma c {m k : ℕ} (hm : 0 < m) : coeff m (column k) = T m k := by
  rw [column, coeff_mk, T]; split_ifs <;> omega

theorem partOne : ∀ k : ℕ, 1 ≤ k →
    column k * ((1 - X - X ^ 2) * (1 - X ^ k)) = X ^ k * (1 - X ^ 2) := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    have : column 1 * (1 - X - X ^ 2) = X + X ^ 2 := by
      ext (_ | _ | _ | n) <;> simp [column, T, mul_sub, coeff_mul_X_pow', coeff_X_pow, coeff_X, Nat.fib_add_two]
    linear_combination (1 - X) * this
  | succ n hn ih =>
    have h : column (n + 1) = (∑ i ∈ range n, X ^ (i + 1)) * (column n - column (n + 1)) := by
      ext m
      simp only [sum_mul, map_sum, coeff_X_pow_mul']
      by_cases n + 1 ≤ m
      · rw [c (by omega), T, if_neg (by omega), dif_neg (by omega), Nat.add_sub_cancel, sum_range]
        exact sum_congr rfl fun i _ => by rw [if_pos (by omega), map_sub, c (by omega), c (by omega)]
      · simp (disch := omega) [column, if_neg]
    have g : (∑ i ∈ range n, (X : PowerSeries ℤ) ^ (i + 1)) * (1 - X) = X * (1 - X ^ n) := by
      simp only [pow_succ, ← sum_mul]
      linear_combination X * geom_sum_mul_neg (X : PowerSeries ℤ) n
    linear_combination (1 - X - X ^ 2) * ((1 - X) * h + (column n - column (n + 1)) * g) + X * ih

/-! Part (ii). -/

open scoped PowerSeries.WithPiTopology

/-- The y^k coefficient of the sum: x^k/(1-x^k) for k ≥ 1 and 0 for k = 0. -/
noncomputable def cf (k : ℕ) : PowerSeries ℚ := if k = 0 then 0 else X ^ k * (1 - X ^ k)⁻¹

lemma cc_ne (k : ℕ) (hk : 1 ≤ k) : constantCoeff (1 - X ^ k : PowerSeries ℚ) ≠ 0 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  simp

lemma cc_ne' : constantCoeff (1 - X - X ^ 2 : PowerSeries ℚ) ≠ 0 := by
  simp

lemma term_coeff (i d : ℕ) :
    coeff d ((xx * yy) ^ (i + 1) * C ((1 - X ^ (i + 1) : PowerSeries ℚ)⁻¹)) =
      if d = i + 1 then cf (i + 1) else 0 := by
  have : (xx * yy) ^ (i + 1) * C ((1 - X ^ (i + 1) : PowerSeries ℚ)⁻¹) =
      C (X ^ (i + 1) * (1 - X ^ (i + 1))⁻¹) * X ^ (i + 1) := by
    rw [xx, yy, mul_pow, map_mul, map_pow]; ring
  rw [this, coeff_C_mul, coeff_X_pow, cf, if_neg (Nat.succ_ne_zero i)]
  split_ifs <;> simp

lemma hasSum_terms :
    HasSum (fun i : ℕ => (xx * yy) ^ (i + 1) * C ((1 - X ^ (i + 1) : PowerSeries ℚ)⁻¹))
      (PowerSeries.mk cf) := by
  rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]
  intro d
  simp only [term_coeff, coeff_mk]
  rcases d with _ | j
  · have : (fun i : ℕ => if (0 : ℕ) = i + 1 then cf (i + 1) else 0) = fun _ => 0 := by
      funext i; rw [if_neg (by omega)]
    rw [this, cf, if_pos rfl]; exact hasSum_zero
  · have : (fun i : ℕ => if j + 1 = i + 1 then cf (i + 1) else 0) =
        fun i => if i = j then cf (j + 1) else 0 := by
      funext i
      by_cases h : i = j
      · subst h; simp
      · rw [if_neg (by omega), if_neg h]
    rw [this]; exact hasSum_ite_eq j _

lemma tsum_terms :
    ∑' i : ℕ, (xx * yy) ^ (i + 1) * C ((1 - X ^ (i + 1) : PowerSeries ℚ)⁻¹) = PowerSeries.mk cf :=
  hasSum_terms.tsum_eq

/-- x^k/(1-x^k) = Sum_{k ∣ n, n ≥ k} x^n. -/
lemma cf_eq (k : ℕ) (hk : 1 ≤ k) :
    X ^ k * (1 - X ^ k : PowerSeries ℚ)⁻¹ = PowerSeries.mk fun n => if k ≤ n ∧ k ∣ n then 1 else 0 := by
  symm
  rw [PowerSeries.eq_mul_inv_iff_mul_eq (cc_ne k hk)]
  ext n
  rw [mul_sub, mul_one, map_sub, coeff_mul_X_pow', coeff_mk, coeff_X_pow]
  by_cases hkn : k ≤ n
  · rw [if_pos hkn, coeff_mk]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + k := ⟨n - k, by omega⟩
    rw [Nat.add_sub_cancel]
    have hdv : (k ∣ m + k) ↔ k ∣ m := Nat.dvd_add_self_right
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · subst h0; simp; omega
    · have hne : m + k ≠ k := by omega
      rw [if_neg hne]
      by_cases hd : k ∣ m
      · have : k ≤ m := Nat.le_of_dvd hpos hd
        simp [hd, this, hdv]
      · simp [hd, hdv]
  · rw [if_neg hkn, if_neg (fun h => hkn h.1), if_neg (by omega)]; simp

/-- Column k over ℚ from (i). -/
lemma col_eq (k : ℕ) (hk : 1 ≤ k) :
    (PowerSeries.mk fun n => if k ≤ n then (T n k : ℚ) else 0) =
      (1 - X ^ 2) * (1 - X - X ^ 2)⁻¹ * (X ^ k * (1 - X ^ k)⁻¹) := by
  set Q : PowerSeries ℚ := PowerSeries.mk fun n => if k ≤ n then (T n k : ℚ) else 0 with hQ
  have hmap : map (Int.castRingHom ℚ) (column k) = Q := by
    ext n; rw [coeff_map, column, coeff_mk, hQ, coeff_mk]; split_ifs <;> simp
  have h1 := congrArg (map (Int.castRingHom ℚ)) (partOne k hk)
  simp only [map_mul, map_sub, map_one, map_pow, map_X, hmap] at h1
  have ha : (1 - X - X ^ 2 : PowerSeries ℚ) * (1 - X - X ^ 2)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ cc_ne'
  have hb : (1 - X ^ k : PowerSeries ℚ) * (1 - X ^ k)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (cc_ne k hk)
  linear_combination (1 - X - X ^ 2 : PowerSeries ℚ)⁻¹ * (1 - X ^ k)⁻¹ * h1 -
    Q * (1 - X ^ k) * (1 - X ^ k)⁻¹ * ha - Q * hb

theorem partTwo : bigf = C ((1 - X ^ 2) * (1 - X - X ^ 2)⁻¹) *
        ∑' i : ℕ, (xx * yy) ^ (i + 1) * C ((1 - X ^ (i + 1))⁻¹) ∧
      ∑' i : ℕ, (xx * yy) ^ (i + 1) * C ((1 - X ^ (i + 1))⁻¹) = divTri := by
  rw [tsum_terms]
  constructor
  · ext1 k
    rw [bigf, coeff_mk, coeff_C_mul, coeff_mk, cf]
    rcases Nat.eq_zero_or_pos k with h0 | hpos
    · subst h0; rw [if_pos rfl, mul_zero]; ext n; simp
    · rw [if_neg (by omega), ← col_eq k hpos]
      ext n; rw [coeff_mk, coeff_mk]
      by_cases h : k ≤ n
      · rw [if_pos ⟨hpos, h⟩, if_pos h]
      · rw [if_neg (fun h' => h h'.2), if_neg h]
  · ext1 k
    rw [divTri, coeff_mk, coeff_mk, cf]
    rcases Nat.eq_zero_or_pos k with h0 | hpos
    · subst h0; rw [if_pos rfl]; ext n; simp
    · rw [if_neg (by omega), cf_eq k hpos]
      ext n; rw [coeff_mk, coeff_mk]
      by_cases h : k ≤ n ∧ k ∣ n
      · rw [if_pos h, if_pos ⟨hpos, h⟩]
      · rw [if_neg h, if_neg (fun h' => h h'.2)]

end MatharA178534C2

theorem OMA.solution : type_of% @OMA.S_oeis_a178534_c2.main :=
  ⟨MatharA178534C2.partOne, MatharA178534C2.partTwo⟩
