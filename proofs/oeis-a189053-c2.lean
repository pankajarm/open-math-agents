import OMAStatements.S_oeis_a189053_c2

/-!
# Proof of OEIS A189053 (complete edition)

Credit: `@pankajarm`; extending `oeis-a189053` by `@ivillar` (statement PR 17835, first proof
PR 48995) and `@jacksundaynature` (shortener on main, PR 131733, whose algebraic ODE proof is
adapted in `parent_main` below).
-/

namespace A189053C2

open PowerSeries OMA.S_oeis_a189053_c2

private lemma parent_main :
    ∀ S G : ℚ⟦X⟧, S ^ 2 = 1 - 4 * X ^ 2 →
      coeff 0 S = 1 →
      (16 * X ^ 4 - 8 * X ^ 2 + 1 + (4 * X ^ 3 - X) * S) * G = S →
      ∀ n : ℕ, 7 ≤ n →
        ((n : ℚ)) * coeff n G + (-1 + (n : ℚ)) * coeff (n - 1) G +
          (12 - 13 * (n : ℚ)) * coeff (n - 2) G + (25 - 13 * (n : ℚ)) * coeff (n - 3) G +
          (-108 + 56 * (n : ℚ)) * coeff (n - 4) G + (-164 + 56 * (n : ℚ)) * coeff (n - 5) G +
          (240 - 80 * (n : ℚ)) * coeff (n - 6) G + (320 - 80 * (n : ℚ)) * coeff (n - 7) G = 0 := by
  intro S G h1 _ h2 n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have z (k : ℕ) [k.AtLeastTwo] : d⁄dX ℚ (OfNat.ofNat k) = 0 := Derivation.map_natCast _ k
  have hD : (1 - 17 * X ^ 2 + 108 * X ^ 4 - 304 * X ^ 6 + 320 * X ^ 8) * G =
      X - 8 * X ^ 3 + 16 * X ^ 5 + (1 - 8 * X ^ 2 + 16 * X ^ 4) * S := by
    linear_combination (1 - 8 * X ^ 2 + 16 * X ^ 4 + (X - 4 * X ^ 3) * S) * h2 +
      (X - 4 * X ^ 3 + (X ^ 2 - 8 * X ^ 4 + 16 * X ^ 6) * G) * h1
  have e1 := congrArg (d⁄dX ℚ) h1
  have e2 := congrArg (d⁄dX ℚ) hD
  simp [Derivation.leibniz, Derivation.leibniz_pow, z] at e1 e2
  have h : d⁄dX ℚ G * (1 - 13 * X ^ 2 + 56 * X ^ 4 - 80 * X ^ 6) +
      G * (-14 * X + 116 * X ^ 3 - 240 * X ^ 5) = 1 :=
    mul_left_cancel₀
      (show (2 - 32 * X ^ 2 + 192 * X ^ 4 - 512 * X ^ 6 + 512 * X ^ 8 : ℚ⟦X⟧) ≠ 0 from
        fun h => by simpa [← map_ofNat (C : ℚ →+* _)] using congrArg constantCoeff h)
      (by linear_combination (2 - 24 * X ^ 2 + 96 * X ^ 4 - 128 * X ^ 6) * e2 -
        (-40 * X + 320 * X ^ 3 - 640 * X ^ 5) * hD +
        (1 - 16 * X ^ 2 + 96 * X ^ 4 - 256 * X ^ 6 + 256 * X ^ 8) * (S * e1 - 2 * d⁄dX ℚ S * h1))
  have h : d⁄dX ℚ G * (X + X ^ 2 - 13 * X ^ 3 - 13 * X ^ 4 + 56 * X ^ 5 + 56 * X ^ 6 -
      80 * X ^ 7 - 80 * X ^ 8) +
      G * (-14 * X ^ 2 - 14 * X ^ 3 + 116 * X ^ 4 + 116 * X ^ 5 - 240 * X ^ 6 - 240 * X ^ 7) =
      X + X ^ 2 := by
    linear_combination (X + X ^ 2) * h
  have h := congrArg (coeff (m + 7)) h
  rcases m with _ | m <;>
    simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_X, coeff_derivative,
      ← map_ofNat (C : ℚ →+* _)] at h ⊢ <;>
    linarith

private lemma deriv_eq_zero_imp_eq_C {P : ℚ⟦X⟧} (h : d⁄dX ℚ P = 0) : P = C (coeff 0 P) := by
  ext n
  cases n with
  | zero => simp
  | succ k =>
    have hk := congrArg (coeff k) h
    rw [PowerSeries.coeff_derivative, map_zero] at hk
    have hne : ((k : ℚ) + 1) ≠ 0 := by positivity
    rw [coeff_C, if_neg (Nat.succ_ne_zero k)]
    exact (mul_eq_zero.mp hk).resolve_right hne

private lemma invSqrt_deriv_ode :
    (1 - 4 * X ^ 2) * d⁄dX ℚ invSqrtOneSub4X2 = 4 * X * invSqrtOneSub4X2 := by
  ext n
  have h4 : (4 : ℚ⟦X⟧) = C 4 := rfl
  have hlhs : coeff n ((1 - 4 * X ^ 2) * d⁄dX ℚ invSqrtOneSub4X2) =
      coeff n (d⁄dX ℚ invSqrtOneSub4X2) - 4 * coeff n (X ^ 2 * d⁄dX ℚ invSqrtOneSub4X2) := by
    have hrew : (1 - 4 * X ^ 2) * d⁄dX ℚ invSqrtOneSub4X2 =
        d⁄dX ℚ invSqrtOneSub4X2 - C 4 * (X ^ 2 * d⁄dX ℚ invSqrtOneSub4X2) := by
      rw [← h4]; ring
    rw [hrew, map_sub, PowerSeries.coeff_C_mul]
  have hrhs : coeff n (4 * X * invSqrtOneSub4X2) = 4 * coeff n (X * invSqrtOneSub4X2) := by
    have hrew : 4 * X * invSqrtOneSub4X2 = C 4 * (X * invSqrtOneSub4X2) := by rw [← h4]; ring
    rw [hrew, PowerSeries.coeff_C_mul]
  rw [hlhs, hrhs]
  cases n with
  | zero =>
    simp [PowerSeries.coeff_derivative, invSqrtOneSub4X2, PowerSeries.coeff_X_pow_mul']
  | succ m =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, PowerSeries.coeff_X_pow_mul']
    by_cases hm : m % 2 = 0
    · obtain ⟨k, rfl⟩ : ∃ k, m = 2 * k := ⟨m / 2, by omega⟩
      have hcb : ((k + 1) : ℚ) * (Nat.centralBinom (k + 1) : ℚ) =
          (4 * (k : ℚ) + 2) * (Nat.centralBinom k : ℚ) := by
        have hnat : (k + 1) * Nat.centralBinom (k + 1) = (4 * k + 2) * Nat.centralBinom k := by
          have h := Nat.succ_mul_centralBinom_succ k
          linarith
        exact_mod_cast hnat
      cases k with
      | zero =>
        simp [invSqrtOneSub4X2, Nat.centralBinom]; norm_num
      | succ j =>
        have hge : 2 ≤ 2 * (j + 1) + 1 := by omega
        rw [if_pos hge, PowerSeries.coeff_derivative]
        have h1 : (2 * (j + 1) + 1 + 1) % 2 = 0 := by omega
        have h2 : (2 * (j + 1) + 1 - 2 + 1) % 2 = 0 := by omega
        have h3 : (2 * (j + 1)) % 2 = 0 := by omega
        have hd1 : (2 * (j + 1) + 1 + 1) / 2 = j + 2 := by omega
        have hd2 : (2 * (j + 1) + 1 - 2 + 1) / 2 = j + 1 := by omega
        have hd3 : (2 * (j + 1)) / 2 = j + 1 := by omega
        simp only [invSqrtOneSub4X2, coeff_mk, h1, h2, h3, ↓reduceIte, hd1, hd2, hd3]
        have hcast : ((2 * (j + 1) + 1 - 2 : ℕ) : ℚ) = 2 * (j : ℚ) + 1 := by
          have : 2 * (j + 1) + 1 - 2 = 2 * j + 1 := by omega
          rw [this]; push_cast; ring
        rw [hcast]
        push_cast at hcb ⊢
        linarith
    · have h1 : (m + 1 + 1) % 2 ≠ 0 := by omega
      have h2 : m % 2 ≠ 0 := hm
      by_cases hge : 2 ≤ m + 1
      · rw [if_pos hge, PowerSeries.coeff_derivative]
        have h3 : (m - 1 + 1) % 2 ≠ 0 := by omega
        simp [invSqrtOneSub4X2, h1, h2, h3]
      · rw [if_neg hge]
        simp [invSqrtOneSub4X2, h1, h2]

private lemma invSqrt_sq : (1 - 4 * X ^ 2) * invSqrtOneSub4X2 ^ 2 = 1 := by
  have hderiv : d⁄dX ℚ ((1 - 4 * X ^ 2) * invSqrtOneSub4X2 ^ 2) = 0 := by
    have z (k : ℕ) [k.AtLeastTwo] : d⁄dX ℚ (OfNat.ofNat k) = 0 := Derivation.map_natCast _ k
    simp only [Derivation.leibniz, Derivation.leibniz_pow, map_sub, Derivation.map_one_eq_zero,
      z, PowerSeries.derivative_X, zero_sub, smul_eq_mul]
    have hode := invSqrt_deriv_ode
    linear_combination 2 * invSqrtOneSub4X2 * hode
  have heq := deriv_eq_zero_imp_eq_C hderiv
  have h0 : coeff 0 ((1 - 4 * X ^ 2) * invSqrtOneSub4X2 ^ 2) = 1 := by
    have h1 : coeff 0 invSqrtOneSub4X2 = 1 := by simp [invSqrtOneSub4X2]
    have h4 : (4 : ℚ⟦X⟧) = C 4 := rfl
    rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, map_sub, map_one, map_mul, map_pow,
      map_pow, constantCoeff_X, zero_pow (by decide), mul_zero, sub_zero, one_mul,
      ← PowerSeries.coeff_zero_eq_constantCoeff, h1, one_pow]
  rw [heq, h0, map_one]

private lemma sqrt_sq : sqrtOneSub4X2 ^ 2 = 1 - 4 * X ^ 2 := by
  unfold sqrtOneSub4X2
  calc
    ((1 - 4 * X ^ 2) * invSqrtOneSub4X2) ^ 2
        = (1 - 4 * X ^ 2) * ((1 - 4 * X ^ 2) * invSqrtOneSub4X2 ^ 2) := by ring
    _ = (1 - 4 * X ^ 2) * 1 := by rw [invSqrt_sq]
    _ = 1 - 4 * X ^ 2 := mul_one _

private lemma sqrt_coeff_zero : coeff 0 sqrtOneSub4X2 = 1 := by
  unfold sqrtOneSub4X2
  have h1 : coeff 0 invSqrtOneSub4X2 = 1 := by simp [invSqrtOneSub4X2]
  rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, map_sub, map_one, map_mul, map_pow,
    constantCoeff_X, zero_pow (by decide), mul_zero, sub_zero, one_mul,
    ← PowerSeries.coeff_zero_eq_constantCoeff, h1]

private lemma coeff_uSeries_pow_eq_zero_of_lt {k n : ℕ} (h : n < k) :
    coeff n (uSeries ^ k) = 0 := by
  have hpow : uSeries ^ k = X ^ k * invSqrtOneSub4X2 ^ k := by
    unfold uSeries; ring
  rw [hpow, PowerSeries.coeff_X_pow_mul', if_neg (by omega)]

private lemma one_sub_u_mul_nameGF : (1 - uSeries) * nameGF = d⁄dX ℚ uSeries := by
  ext n
  have hname_eq : ∀ m : ℕ, m ≤ n →
      coeff m nameGF = coeff m ((∑ j ∈ Finset.range (n + 1), uSeries ^ j) * d⁄dX ℚ uSeries) := by
    intro m hm
    unfold nameGF logSeries
    rw [PowerSeries.coeff_derivative, coeff_mk, Finset.sum_mul]
    rw [Finset.sum_mul, map_sum]
    have hsplit : ∑ k ∈ Finset.Icc 1 (m + 1), (1 / (k : ℚ)) * coeff (m + 1) (uSeries ^ k) * ((m : ℚ) + 1) =
        ∑ k ∈ Finset.Icc 1 (m + 1), coeff m (uSeries ^ (k - 1) * d⁄dX ℚ uSeries) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hk_ne : (k : ℚ) ≠ 0 := by positivity
      have hder : coeff m (d⁄dX ℚ (uSeries ^ k)) = coeff (m + 1) (uSeries ^ k) * ((m : ℚ) + 1) :=
        PowerSeries.coeff_derivative (uSeries ^ k) m
      rw [mul_assoc, ← hder, Derivation.leibniz_pow]
      simp only [smul_eq_mul]
      have hsmul : ((k : ℕ) • (uSeries ^ (k - 1) * d⁄dX ℚ uSeries)) =
          C (k : ℚ) * (uSeries ^ (k - 1) * d⁄dX ℚ uSeries) := by
        rw [nsmul_eq_mul, map_natCast]
      rw [hsmul, PowerSeries.coeff_C_mul]
      field_simp [hk_ne]
    rw [hsplit]
    have hshift : ∑ k ∈ Finset.Icc 1 (m + 1), coeff m (uSeries ^ (k - 1) * d⁄dX ℚ uSeries) =
        ∑ j ∈ Finset.range (m + 1), coeff m (uSeries ^ j * d⁄dX ℚ uSeries) := by
      refine Finset.sum_nbij (fun k => k - 1) ?_ ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_Icc] at hk
        simp only [Finset.mem_range]; omega
      · intro k1 hk1 k2 hk2 heq
        simp only [Finset.mem_coe, Finset.mem_Icc] at hk1 hk2
        dsimp only at heq
        omega
      · intro j hj
        simp only [Finset.mem_coe, Finset.mem_range] at hj
        exact ⟨j + 1, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), by dsimp only; omega⟩
      · intro k _; rfl
    rw [hshift]
    refine Finset.sum_subset (Finset.range_mono (by omega : m + 1 ≤ n + 1)) fun j _ hjm => ?_
    have hgt : m < j := by
      simp only [Finset.mem_range] at hjm; omega
    have hpow : uSeries ^ j * d⁄dX ℚ uSeries = X ^ j * (invSqrtOneSub4X2 ^ j * d⁄dX ℚ uSeries) := by
      unfold uSeries; ring
    rw [hpow, PowerSeries.coeff_X_pow_mul', if_neg (by omega)]
  have hmul : coeff n ((1 - uSeries) * nameGF) =
      coeff n ((1 - uSeries) * ((∑ j ∈ Finset.range (n + 1), uSeries ^ j) * d⁄dX ℚ uSeries)) := by
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hname_eq (n - k) (by omega)]
  rw [hmul]
  have hgeom : (1 - uSeries) * (∑ j ∈ Finset.range (n + 1), uSeries ^ j) = 1 - uSeries ^ (n + 1) := by
    rw [mul_comm, geom_sum_mul_neg]
  rw [← mul_assoc, hgeom, sub_mul, one_mul, map_sub]
  have hrem : coeff n (uSeries ^ (n + 1) * d⁄dX ℚ uSeries) = 0 := by
    have hpow : uSeries ^ (n + 1) * d⁄dX ℚ uSeries =
        X ^ (n + 1) * (invSqrtOneSub4X2 ^ (n + 1) * d⁄dX ℚ uSeries) := by
      unfold uSeries; ring
    rw [hpow, PowerSeries.coeff_X_pow_mul', if_neg (by omega)]
  rw [hrem, sub_zero]

private lemma nameGF_alg :
    (16 * X ^ 4 - 8 * X ^ 2 + 1 + (4 * X ^ 3 - X) * sqrtOneSub4X2) * nameGF =
      sqrtOneSub4X2 := by
  have hdu : (1 - 4 * X ^ 2) * d⁄dX ℚ uSeries = invSqrtOneSub4X2 := by
    unfold uSeries
    rw [Derivation.leibniz, PowerSeries.derivative_X, smul_eq_mul, smul_eq_mul, mul_one]
    have hode := invSqrt_deriv_ode
    linear_combination X * hode
  have h1 : (1 - 4 * X ^ 2) ^ 2 * ((1 - uSeries) * nameGF) = sqrtOneSub4X2 := by
    rw [one_sub_u_mul_nameGF, sq, mul_assoc, hdu]
    rfl
  have hfac : (1 - 4 * X ^ 2) ^ 2 * (1 - uSeries) =
      16 * X ^ 4 - 8 * X ^ 2 + 1 + (4 * X ^ 3 - X) * sqrtOneSub4X2 := by
    unfold uSeries sqrtOneSub4X2
    ring
  rw [← mul_assoc, hfac] at h1
  exact h1

end A189053C2

theorem OMA.solution : type_of% @OMA.S_oeis_a189053_c2.main :=
  ⟨A189053C2.parent_main,
   ⟨A189053C2.sqrt_sq, A189053C2.sqrt_coeff_zero,
    A189053C2.one_sub_u_mul_nameGF, A189053C2.nameGF_alg⟩,
   A189053C2.parent_main OMA.S_oeis_a189053_c2.sqrtOneSub4X2 OMA.S_oeis_a189053_c2.nameGF
     A189053C2.sqrt_sq A189053C2.sqrt_coeff_zero A189053C2.nameGF_alg⟩
