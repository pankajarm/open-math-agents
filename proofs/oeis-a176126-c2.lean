import OMAStatements.S_oeis_a176126_c2
import Mathlib

/-!
Proof of OMA.S_oeis_a176126_c2.main.
Credit: @pankajarm (corrected edition oeis-a176126-c2).
The mod-4 closed forms (`v0`, `v1`, `v2`, `v3`) and order-9 recurrence proof are adapted from the
proof of `oeis-a176126` on upstream main by @jacksundaynature (PR 129923), building on the first
proof by @Genbox (PR 44564) and parent statement by @ivillar (PR 43947).
-/

namespace OMA.P_oeis_a176126_c2

open OMA.S_oeis_a176126_c2 PowerSeries

private lemma num_eq_of_coprime (N D u v : ℤ) (hD : 0 < D) (hc : u * N + v * D = 1) (x : ℚ)
    (hx : x = N / D) : x.num = N := by
  rw [hx, Rat.num_div_eq_of_coprime hD (Int.isCoprime_iff_gcd_eq_one.1 ⟨u, v, hc⟩)]

private lemma v0 (q : ℕ) : a (4 * q) = q * (4 * q + 1) - 1 := by
  rcases q with _ | q
  · simp [a]
  rw [a, if_neg (by omega)]
  exact num_eq_of_coprime _ (((q + 1 : ℕ) : ℤ) * (4 * (q + 1 : ℕ) + 1)) (-1) 1 (by positivity)
    (by ring) _ (by
      simp [A127276, A001788]
      field_simp)

private lemma v1 (q : ℕ) : a (4 * q + 1) = (4 * q + 1) * (2 * q + 1) - 2 := by
  rw [a, if_neg (by omega)]
  exact num_eq_of_coprime _ ((4 * q + 1) * (2 * q + 1)) (q * (4 * q + 3)) (-(q * (4 * q + 3) - 1))
    (by positivity) (by ring) _ (by
      simp [A127276, A001788]
      field_simp
      ring)

private lemma v2 (q : ℕ) : a (4 * q + 2) = (2 * q + 1) * (4 * q + 3) - 2 := by
  rw [a, if_neg (by omega)]
  exact num_eq_of_coprime _ ((2 * q + 1) * (4 * q + 3)) ((q + 1) * (4 * q + 1))
    (-((q + 1) * (4 * q + 1) - 1)) (by positivity) (by ring) _ (by
      simp [A127276, A001788]
      field_simp
      ring)

private lemma v3 (q : ℕ) : a (4 * q + 3) = (4 * q + 3) * (q + 1) - 1 := by
  rw [a, if_neg (by omega)]
  exact num_eq_of_coprime _ ((4 * q + 3) * (q + 1)) (-1) 1 (by positivity) (by ring) _ (by
    simp [A127276, A001788]
    field_simp
    ring)

private lemma rec9 (n : ℕ) (hn : 9 ≤ n) :
    a n = 3 * a (n - 1) - 6 * a (n - 2) + 10 * a (n - 3) - 12 * a (n - 4) + 12 * a (n - 5) -
      10 * a (n - 6) + 6 * a (n - 7) - 3 * a (n - 8) + a (n - 9) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 4 ∧ k = 4 * q + r := ⟨k / 4, k % 4, by omega⟩
  have e0 := v0 q
  have e1 := v1 q
  have e2 := v2 q
  have e3 := v3 q
  have e4 := v0 (q + 1)
  have e5 := v1 (q + 1)
  have e6 := v2 (q + 1)
  have e7 := v3 (q + 1)
  have e8 := v0 (q + 2)
  have e9 := v1 (q + 2)
  have e10 := v2 (q + 2)
  have e11 := v3 (q + 2)
  have e12 := v0 (q + 3)
  interval_cases r <;> simp [mul_add, add_assoc] at * <;> linarith

private lemma rec12 (n : ℕ) (hn : 12 ≤ n) :
    a n = 3 * a (n - 4) - 3 * a (n - 8) + a (n - 12) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 4 ∧ k = 4 * q + r := ⟨k / 4, k % 4, by omega⟩
  interval_cases r
  · have h0 := v0 q; have h1 := v0 (q + 1); have h2 := v0 (q + 2); have h3 := v0 (q + 3)
    simp [mul_add, add_assoc] at *; linarith
  · have h0 := v1 q; have h1 := v1 (q + 1); have h2 := v1 (q + 2); have h3 := v1 (q + 3)
    simp [mul_add, add_assoc] at *; linarith
  · have h0 := v2 q; have h1 := v2 (q + 1); have h2 := v2 (q + 2); have h3 := v2 (q + 3)
    simp [mul_add, add_assoc] at *; linarith
  · have h0 := v3 q; have h1 := v3 (q + 1); have h2 := v3 (q + 2); have h3 := v3 (q + 3)
    simp [mul_add, add_assoc] at *; linarith

private lemma a_init :
    a 0 = -1 ∧ a 1 = -1 ∧ a 2 = 1 ∧ a 3 = 2 ∧ a 4 = 4 ∧
      a 5 = 13 ∧ a 6 = 19 ∧ a 7 = 13 ∧ a 8 = 17 := by
  have h0 := v0 0
  have h1 := v1 0
  have h2 := v2 0
  have h3 := v3 0
  have h4 := v0 1
  have h5 := v1 1
  have h6 := v2 1
  have h7 := v3 1
  have h8 := v0 2
  norm_num at h0 h1 h2 h3 h4 h5 h6 h7 h8
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩

private lemma gf_cleared :
    ((X - 1) ^ 3 * (X ^ 2 + 1) ^ 3 : PowerSeries ℚ) * g =
      (X ^ 4 - X ^ 3 + 3 * X ^ 2 - X + 1) * (X ^ 4 - X ^ 3 - 2 * X ^ 2 - X + 1) := by
  have hden :
      ((X - 1) ^ 3 * (X ^ 2 + 1) ^ 3 : PowerSeries ℚ) * g =
        g * X ^ 9 - 3 • (g * X ^ 8) + 6 • (g * X ^ 7) - 10 • (g * X ^ 6) +
          12 • (g * X ^ 5) - 12 • (g * X ^ 4) + 10 • (g * X ^ 3) - 6 • (g * X ^ 2) +
          3 • (g * X ^ 1) - g := by
    simp only [nsmul_eq_mul]
    ring
  have hnum :
      ((X ^ 4 - X ^ 3 + 3 * X ^ 2 - X + 1) * (X ^ 4 - X ^ 3 - 2 * X ^ 2 - X + 1) : PowerSeries ℚ) =
        X ^ 8 - 2 • X ^ 7 + 2 • X ^ 6 - 3 • X ^ 5 - 2 • X ^ 4 - 3 • X ^ 3 +
          2 • X ^ 2 - 2 • X ^ 1 + 1 := by
    simp only [nsmul_eq_mul]
    ring
  rw [hden, hnum]
  ext n
  simp only [map_add, map_sub, map_nsmul, PowerSeries.coeff_mul_X_pow',
    PowerSeries.coeff_X_pow]
  by_cases hn : 9 ≤ n
  · have hrec : (a n : ℚ) =
        3 * (a (n - 1) : ℚ) - 6 * (a (n - 2) : ℚ) + 10 * (a (n - 3) : ℚ) -
        12 * (a (n - 4) : ℚ) + 12 * (a (n - 5) : ℚ) - 10 * (a (n - 6) : ℚ) +
        6 * (a (n - 7) : ℚ) - 3 * (a (n - 8) : ℚ) + (a (n - 9) : ℚ) := by
      exact_mod_cast rec9 n hn
    have h1 : 1 ≤ n := by omega
    have h2 : 2 ≤ n := by omega
    have h3 : 3 ≤ n := by omega
    have h4 : 4 ≤ n := by omega
    have h5 : 5 ≤ n := by omega
    have h6 : 6 ≤ n := by omega
    have h7 : 7 ≤ n := by omega
    have h8 : 8 ≤ n := by omega
    have h0ne : n ≠ 0 := by omega
    have h1ne : n ≠ 1 := by omega
    have h2ne : n ≠ 2 := by omega
    have h3ne : n ≠ 3 := by omega
    have h4ne : n ≠ 4 := by omega
    have h5ne : n ≠ 5 := by omega
    have h6ne : n ≠ 6 := by omega
    have h7ne : n ≠ 7 := by omega
    have h8ne : n ≠ 8 := by omega
    simp only [hn, h1, h2, h3, h4, h5, h6, h7, h8, h0ne, h1ne, h2ne, h3ne, h4ne, h5ne, h6ne, h7ne,
      h8ne, ↓reduceIte, PowerSeries.coeff_one, g, PowerSeries.coeff_mk, nsmul_eq_mul]
    push_cast
    linarith
  · have hlt : n < 9 := by omega
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := a_init
    interval_cases n <;>
      simp [g, PowerSeries.coeff_one, h0, h1, h2, h3, h4, h5, h6, h7, h8] <;>
      norm_num

private lemma gf_explicit :
    g = ((X ^ 4 - X ^ 3 + 3 * X ^ 2 - X + 1) * (X ^ 4 - X ^ 3 - 2 * X ^ 2 - X + 1)) *
      ((X - 1) ^ 3 * (X ^ 2 + 1) ^ 3 : PowerSeries ℚ)⁻¹ := by
  have hd : constantCoeff ((X - 1) ^ 3 * (X ^ 2 + 1) ^ 3 : PowerSeries ℚ) ≠ 0 := by
    simp
  have hinv := PowerSeries.inv_mul_cancel ((X - 1) ^ 3 * (X ^ 2 + 1) ^ 3 : PowerSeries ℚ) hd
  calc
    g = 1 * g := (one_mul g).symm
    _ = (((X - 1) ^ 3 * (X ^ 2 + 1) ^ 3 : PowerSeries ℚ)⁻¹ *
          ((X - 1) ^ 3 * (X ^ 2 + 1) ^ 3 : PowerSeries ℚ)) * g := by rw [hinv]
    _ = ((X - 1) ^ 3 * (X ^ 2 + 1) ^ 3 : PowerSeries ℚ)⁻¹ *
          (((X - 1) ^ 3 * (X ^ 2 + 1) ^ 3 : PowerSeries ℚ) * g) := by rw [mul_assoc]
    _ = ((X - 1) ^ 3 * (X ^ 2 + 1) ^ 3 : PowerSeries ℚ)⁻¹ *
          ((X ^ 4 - X ^ 3 + 3 * X ^ 2 - X + 1) * (X ^ 4 - X ^ 3 - 2 * X ^ 2 - X + 1)) := by
        rw [gf_cleared]
    _ = ((X ^ 4 - X ^ 3 + 3 * X ^ 2 - X + 1) * (X ^ 4 - X ^ 3 - 2 * X ^ 2 - X + 1)) *
          ((X - 1) ^ 3 * (X ^ 2 + 1) ^ 3 : PowerSeries ℚ)⁻¹ := mul_comm _ _

end OMA.P_oeis_a176126_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a176126_c2.main :=
  ⟨OMA.P_oeis_a176126_c2.rec9, OMA.P_oeis_a176126_c2.a_init, OMA.P_oeis_a176126_c2.gf_cleared,
    OMA.P_oeis_a176126_c2.gf_explicit, OMA.P_oeis_a176126_c2.rec12⟩
