import OMAStatements.S_oeis_a386844_c2

/-!
# Proof of `oeis-a386844-c2`

Adapts the Euler-derivative diagonal proof of `oeis-a386844` on upstream main by `@sturdy4days`
(extending `@vivanpoddar` PR 19571 / PR 25415 and `@hafidh561` PR 129107) to prove all four
conjuncts: Mathar's order-3 recurrence (`n ≥ 3`), Mathar's stronger order-2 recurrence (`n ≥ 2`),
the diagonal power-series identity `a(n) = [X^n] ((1 + X)^(3n + 2) * (1 - X)^(-(2n + 1)))`, and
the initial values `a 0 = 1, a 1 = 8, a 2 = 83`.

Credit: `@pankajarm`; extending `oeis-a386844` by `@vivanpoddar` (statement PR 19571, first
proof PR 25415), `@hafidh561` (PR 129107), and `@sturdy4days` (current proof on main).
-/

open PowerSeries OMA.S_oeis_a386844_c2

noncomputable section
namespace OMA.GF386844C2

private lemma diagonal (n u d w : ℕ) (hu : 2 ≤ u) (t c : ℤ) (Z : PowerSeries ℤ)
    (hz : (1 - C c * X) * Z = 1) :
    coeff n ((1 + C t * X : PowerSeries ℤ) ^ (u * n + d) * Z ^ ((u - 1) * n + w)) =
      ∑ k ∈ Finset.range (n + 1), t ^ k * c ^ (n - k) * ((u * n + d).choose k : ℤ) *
        ((u * n + w - k - 1).choose (n - k) : ℤ) := by
  rw [show (1 + C t * X : PowerSeries ℤ) ^ (u * n + d) =
    rescale t (((1 + Polynomial.X) ^ (u * n + d) : Polynomial ℤ) : PowerSeries ℤ) by simp,
    coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [coeff_rescale, Polynomial.coeff_coe, Polynomial.coeff_one_add_X_pow, Nat.sub_mul, one_mul]
  have := Finset.mem_range.mp hk
  have hle := Nat.mul_le_mul_right n hu
  rw [two_mul] at hle
  cases hm : u * n - n + w with
  | zero => simp [show n = 0 by omega]
  | succ m =>
    have h := congrArg (rescale c) (mk_add_choose_mul_one_sub_pow_eq_one ℤ m)
    rw [map_mul, map_pow, map_sub, map_one, rescale_X] at h
    have hp : (1 - C c * X) ^ (m + 1) * Z ^ (m + 1) = 1 := by rw [← mul_pow, hz, one_pow]
    rw [← left_inv_eq_right_inv h hp, coeff_rescale, coeff_mk,
      Nat.choose_symm_add (a := m), show m + (n - k) = u * n + w - k - 1 by omega]
    ac_rfl

/-- Euler coefficient cancellation, applied to `A^(a + 1) * Z^b * R` with `B * Z = 1`. -/
private lemma euler (a b m : ℕ) (A B Z t c R : PowerSeries ℤ)
    (ha : derivative ℤ A = t) (hb : derivative ℤ B = -c) (hz : B * Z = 1) :
    coeff (m + 1) (A ^ a * Z ^ (b + 1) *
      (X * (((a + 1 : PowerSeries ℤ) * t * B + c * (b : PowerSeries ℤ) * A) * R
        + A * B * derivative ℤ R)
       - (m + 1 : PowerSeries ℤ) * A * B * R)) = 0 := by
  have dz : derivative ℤ Z = c * Z ^ 2 := by
    have h := congrArg (derivative ℤ) hz
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hb, derivative_one] at h
    linear_combination Z * h - derivative ℤ Z * hz
  have dp (k : ℕ) : derivative ℤ (Z ^ k) = k * c * Z ^ (k + 1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Derivation.leibniz, smul_eq_mul, smul_eq_mul, dz, ih, Nat.cast_succ]
      ring
  let f := A ^ (a + 1) * Z ^ b * R
  have h : coeff (m + 1) (X * derivative ℤ f - C (↑(m + 1 : ℕ) : ℤ) * f) = 0 := by
    rw [map_sub, coeff_succ_X_mul, coeff_derivative, coeff_C_mul]
    push_cast
    ring
  rw [← h]
  congr 1
  dsimp only [f]
  rw [Derivation.leibniz, Derivation.leibniz, dp, Derivation.leibniz_pow, ha,
    Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, map_add, map_one, map_natCast]
  simp only [smul_eq_mul, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  linear_combination A ^ a * Z ^ b *
    (X * (((a : PowerSeries ℤ) + 1) * t * R + A * derivative ℤ R)
      - ((m : PowerSeries ℤ) + 1) * A * R) * hz

/-- Move a lag of `j` places into the multiplier of one common series. -/
private lemma shift (u v d w n j : ℕ) (A B Z : PowerSeries ℤ) (hz : B * Z = 1)
    (hj : j ≤ 2) (hn : 2 ≤ n) :
    coeff n (A ^ (u * (n - 2) + d) * Z ^ (v * n + w) * (X ^ j * A ^ (u * (2 - j)) * B ^ (v * j))) =
      coeff (n - j) (A ^ (u * (n - j) + d) * Z ^ (v * (n - j) + w)) := by
  have h : Z ^ (v * n + w) * B ^ (v * j) = Z ^ (v * (n - j) + w) := by
    calc
      _ = Z ^ (v * (n - j) + w) * (B * Z) ^ (v * j) := by
        have e : v * (n - j) + w + v * j = v * n + w := by
          rw [add_right_comm, ← Nat.mul_add, Nat.sub_add_cancel (hj.trans hn)]
        rw [mul_pow, show Z ^ (v * n + w) = Z ^ (v * (n - j) + w) * Z ^ (v * j) by rw [← pow_add, e]]
        ring
      _ = _ := by simp [hz]
  have e : u * (n - 2) + d + u * (2 - j) = u * (n - j) + d := by
    rw [add_right_comm, ← Nat.mul_add, show n - 2 + (2 - j) = n - j by omega]
  rw [show A ^ (u * (n - 2) + d) * Z ^ (v * n + w) * (X ^ j * A ^ (u * (2 - j)) * B ^ (v * j)) =
    X ^ j * (A ^ (u * (n - 2) + d + u * (2 - j)) * (Z ^ (v * n + w) * B ^ (v * j))) by
      rw [pow_add]; ring,
    h, e, coeff_X_pow_mul', if_pos (hj.trans hn)]

set_option maxHeartbeats 4000000 in
/-- Mathar's stronger order-2 recurrence for all `n ≥ 2`. -/
private lemma three (n : ℕ) (hn : 2 ≤ n) :
    (n : ℤ) * (2 * (n : ℤ) - 1) * (5 * (n : ℤ) - 8) * a n
      + (-145 * (n : ℤ) ^ 3 + 362 * (n : ℤ) ^ 2 - 264 * (n : ℤ) + 63) * a (n - 1)
      + 3 * (3 * (n : ℤ) - 1) * (5 * (n : ℤ) - 3) * (3 * (n : ℤ) - 2) * a (n - 2) = 0 := by
  let A : PowerSeries ℤ := 1 + C (1 : ℤ) * X
  let B : PowerSeries ℤ := 1 - C (1 : ℤ) * X
  let Z := rescale (1 : ℤ) (invOneSubPow ℤ 1).val
  have hz : B * Z = 1 := by
    have h := congrArg (rescale (1 : ℤ)) (invOneSubPow ℤ 1).inv_val
    rw [invOneSubPow_inv_eq_one_sub_pow, pow_one, map_mul, map_sub, map_one, rescale_X] at h
    exact h
  let P := A ^ (3 * (n - 2) + 2) * Z ^ (2 * n + 1)
  let T (j : ℕ) := (X : PowerSeries ℤ) ^ j * A ^ (3 * (2 - j)) * B ^ (2 * j)
  have term (j : ℕ) (hj : j ≤ 2) (q : ℤ) :
      coeff n (P * (C q * T j)) = q * a (n - j) := by
    rw [mul_left_comm, coeff_C_mul]
    dsimp only [P, T]
    rw [shift 3 2 2 1 n j A B Z hz hj hn]
    have h := diagonal (n - j) 3 2 1 (by decide) 1 1 Z hz
    simpa [A, a, Nat.sub_sub] using congrArg (q * ·) h
  have ha : derivative ℤ A = C (1 : ℤ) := by
    dsimp only [A]
    rw [map_add, derivative_one, Derivation.leibniz, derivative_C, derivative_X]
    simp
  have hb : derivative ℤ B = -C (1 : ℤ) := by
    dsimp only [B]
    rw [map_sub, derivative_one, Derivation.leibniz, derivative_C, derivative_X]
    simp
  let y : ℤ := n
  let R : PowerSeries ℤ := C (-(y - 1) * (2 * y - 1) * (5 * y - 8))
    + C ((5 * y - 3) * (7 * y ^ 2 - 16 * y + 13)) * X
    + C (35 * y ^ 3 - 261 * y ^ 2 + 303 * y - 93) * X ^ 2
    + C ((3 * y - 1) * (75 * y ^ 2 - 120 * y + 49)) * X ^ 3
    + C (-5 * (y - 1) * (25 * y ^ 2 - 29 * y + 9)) * X ^ 4
  have he := euler (3 * (n - 2) + 2) (2 * n + 1 - 1) (n - 1) A B Z (C 1) (C 1) R ha hb hz
  have h1 : 1 ≤ n := by omega
  have hv : 1 ≤ 2 * n + 1 := by omega
  rw [Nat.sub_add_cancel h1, Nat.sub_add_cancel hv] at he
  have cert :
      X * (((↑(3 * (n - 2) + 2 : ℕ) + 1 : PowerSeries ℤ) * C (1 : ℤ) * B
        + C (1 : ℤ) * ((2 * n + 1 - 1 : ℕ) : PowerSeries ℤ) * A) * R + A * B * derivative ℤ R)
        - (↑(n - 1 : ℕ) + 1 : PowerSeries ℤ) * A * B * R =
        C ((y - 1) * (y * (2 * y - 1) * (5 * y - 8))) * T 0
        + C ((y - 1) * (-145 * y ^ 3 + 362 * y ^ 2 - 264 * y + 63)) * T 1
        + C ((y - 1) * (3 * (3 * y - 1) * (5 * y - 3) * (3 * y - 2))) * T 2 := by
    simp only [R, Derivation.map_add, Derivation.leibniz, Derivation.leibniz_pow,
      derivative_C, derivative_X, smul_eq_mul, nsmul_eq_mul]
    norm_num [A, B, T, y, Nat.cast_sub hn, Nat.cast_sub h1, Nat.cast_sub hv]
    ring
  rw [cert, mul_add P, mul_add P, map_add, map_add, term 0 (by decide),
    term 1 (by decide), term 2 (by decide), Nat.sub_zero] at he
  dsimp only [y] at he
  apply mul_left_cancel₀ (show (n : ℤ) - 1 ≠ 0 by omega)
  rw [mul_zero]
  linear_combination he

set_option maxHeartbeats 1600000 in
private lemma order3 (n : ℕ) (hn : 3 ≤ n) :
    (6 * (n : ℤ) ^ 2 - 3 * (n : ℤ)) * a n
      + (-353 * (n : ℤ) ^ 2 + 1009 * (n : ℤ) - 672) * a (n - 1)
      + (3938 * (n : ℤ) ^ 2 - 15029 * (n : ℤ) + 13872) * a (n - 2)
      + (-3591 * (n : ℤ) ^ 2 + 10773 * (n : ℤ) - 7980) * a (n - 3) = 0 := by
  have h0 := three n (by omega)
  have h1 := three (n - 1) (by omega)
  push_cast [Nat.cast_sub (show 1 ≤ n by omega), Nat.sub_sub] at h1
  have hp : 5 * (n : ℤ) - 8 ≠ 0 := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    push_cast
    ring_nf
    positivity
  apply mul_left_cancel₀ hp
  rw [mul_zero]
  linear_combination 3 * h0 + (-133) * h1

private lemma diag_gf (n : ℕ) :
    a n = PowerSeries.coeff n
      ((1 + PowerSeries.X : PowerSeries ℤ) ^ (3 * n + 2) *
        (PowerSeries.invOneSubPow ℤ 1).val ^ (2 * n + 1)) := by
  have hz : (1 - C (1 : ℤ) * X) * (invOneSubPow ℤ 1).val = 1 := by
    have h := (invOneSubPow ℤ 1).inv_val
    rw [invOneSubPow_inv_eq_one_sub_pow, pow_one] at h
    simpa using h
  have h := diagonal n 3 2 1 (by decide) 1 1 (invOneSubPow ℤ 1).val hz
  simpa [a, show ∀ x, 3 * n + 1 - x - 1 = 3 * n - x from fun x => by omega] using h.symm

end OMA.GF386844C2

theorem OMA.solution : type_of% @OMA.S_oeis_a386844_c2.main :=
  ⟨OMA.GF386844C2.order3, OMA.GF386844C2.three, OMA.GF386844C2.diag_gf, by decide⟩
