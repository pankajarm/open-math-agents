import OMAStatements.S_oeis_a275207_c2
import Mathlib

open PowerSeries Finset OMA.S_oeis_a275207_c2

namespace OMA.P_oeis_a275207_c2

/-- Motzkin walks of length m from height i to height j (steps -1, 0, +1, never below 0), by the first step. -/
def walk : ℕ → ℕ → ℕ → ℕ
  | 0, i, j => if i = j then 1 else 0
  | m + 1, i, j => walk m (i + 1) j + walk m i j + (if 0 < i then walk m (i - 1) j else 0)

lemma walk_succ (m i j : ℕ) :
    walk (m + 1) i j = walk m (i + 1) j + walk m i j + (if 0 < i then walk m (i - 1) j else 0) := rfl

lemma walk_zero (m i h : ℕ) (hh : i + m < h) : walk m i h = 0 := by
  induction m generalizing i with
  | zero => simp [walk]; omega
  | succ m ih =>
    rw [walk_succ, ih (i + 1) (by omega), ih i (by omega)]
    split_ifs
    · rw [ih (i - 1) (by omega)]
    · rfl

/-- Chapman-Kolmogorov. -/
lemma ck (a b : ℕ) : ∀ i j N, i + a < N →
    walk (a + b) i j = ∑ h ∈ range N, walk a i h * walk b h j := by
  induction a with
  | zero =>
    intro i j N hN
    simp only [walk, zero_add, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq]
    simp [show i < N by omega]
  | succ a ih =>
    intro i j N hN
    rw [show a + 1 + b = (a + b) + 1 by ring, walk_succ, ih (i + 1) j N (by omega),
      ih i j N (by omega)]
    simp only [walk_succ, add_mul, Finset.sum_add_distrib]
    split_ifs with hi
    · rw [ih (i - 1) j N (by omega)]
    · simp

lemma walk_one (h j : ℕ) : walk 1 h j = walk 1 j h := by
  simp only [walk]
  split_ifs <;> omega

lemma sym (m : ℕ) : ∀ i j, walk m i j = walk m j i := by
  induction m with
  | zero => intro i j; simp only [walk]; split_ifs <;> omega
  | succ m ih =>
    intro i j
    rw [ck m 1 i j (i + j + m + 2) (by omega), show m + 1 = 1 + m by ring,
      ck 1 m j i (i + j + m + 2) (by omega)]
    apply Finset.sum_congr rfl
    intro h _
    rw [ih i h, walk_one h j, mul_comm]

lemma last (m h : ℕ) :
    walk (m + 1) 0 h = (if 0 < h then walk m 0 (h - 1) else 0) + walk m 0 h + walk m 0 (h + 1) := by
  rw [sym, walk_succ, sym m (h + 1), sym m h]
  split_ifs
  · rw [sym m (h - 1)]; ring
  · ring

lemma refl1 (m : ℕ) : ∀ j, walk m j 1 = walk m (j + 1) 0 + (if 0 < j then walk m (j - 1) 0 else 0) := by
  induction m with
  | zero => intro j; rcases j with _ | _ | j <;> simp [walk]
  | succ m ih =>
    intro j
    rcases j with _ | j
    · simp only [walk_succ]
      rw [ih 1, ih 0]
      simp only [lt_irrefl, if_false, add_zero, Nat.zero_add, if_pos Nat.one_pos, Nat.sub_self]
      ring
    · simp only [walk_succ, if_pos (Nat.succ_pos j), Nat.add_sub_cancel]
      rw [ih (j + 1 + 1), ih (j + 1), ih j]
      simp only [if_pos (Nat.succ_pos (j + 1)), if_pos (Nat.succ_pos j), Nat.add_sub_cancel]
      ring

lemma diag (m : ℕ) : walk m 0 m = 1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [last, if_pos (by omega), Nat.add_sub_cancel, ih, walk_zero m 0 (m + 1) (by omega),
      walk_zero m 0 (m + 1 + 1) (by omega)]

lemma tri_zero (n : ℕ) : motzkinTri n 0 = 1 := by
  rcases n with _ | _ | n <;> simp [motzkinTri]

lemma tri_mid (n k : ℕ) (h1 : 1 ≤ k) (h2 : k ≤ n) :
    motzkinTri (n + 1) k = (if 2 ≤ k then motzkinTri n (k - 2) else 0) + motzkinTri n (k - 1) +
      motzkinTri n k := by
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  show motzkinTri (n + 2) k = _
  simp only [motzkinTri]
  rw [if_neg (by omega), if_pos (by omega)]

lemma tri_top (n : ℕ) (h1 : 1 ≤ n) :
    motzkinTri (n + 1) (n + 1) = motzkinTri n (n - 1) + motzkinTri n n := by
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  show motzkinTri (n + 2) (n + 2) = _
  simp only [motzkinTri]
  rw [if_neg (by omega), if_neg (by omega), if_true, Nat.add_sub_cancel]

lemma tri_eq (n : ℕ) : ∀ k h, k + h = n → motzkinTri n k = walk n 0 h := by
  induction n with
  | zero =>
    intro k h hkh
    obtain ⟨rfl, rfl⟩ : k = 0 ∧ h = 0 := by omega
    rfl
  | succ n ih =>
    intro k h hkh
    rcases k with _ | k
    · obtain rfl : h = n + 1 := by omega
      rw [tri_zero, diag]
    · rcases h with _ | h
      · rw [show k = n by omega]
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · rfl
        · rw [tri_top n hn, ih (n - 1) 1 (by omega), ih n 0 (by omega), last n 0]
          simp only [lt_irrefl, if_false, zero_add]
          ring
      · rw [tri_mid n (k + 1) (by omega) (by omega), last n (h + 1), if_pos (Nat.succ_pos h)]
        simp only [Nat.add_sub_cancel]
        rw [ih k (h + 1) (by omega), ih (k + 1) h (by omega)]
        split_ifs with hk2
        · rw [ih (k + 1 - 2) (h + 1 + 1) (by omega)]
          ring
        · rw [walk_zero n 0 (h + 1 + 1) (by omega)]
          ring

/-- The walk side of the identity: walks of length 2m from 0 to 1 are twice the sum. -/
lemma walk_sum (m : ℕ) :
    walk (m + m) 0 1 = 2 * ∑ k ∈ range m, motzkinTri m k * motzkinTri m (k + 1) := by
  set P : ℕ → ℕ := fun h => walk m 0 h with hP
  have vz : ∀ h, m < h → P h = 0 := fun h hh => walk_zero m 0 h (by omega)
  rw [ck m m 0 1 (m + 2) (by omega)]
  have e1 : ∀ h, walk m 0 h * walk m h 1 = P h * P (h + 1) + (if 0 < h then P h * P (h - 1) else 0) := by
    intro h
    rw [refl1 m h, sym m (h + 1), mul_add]
    split_ifs
    · rw [sym m (h - 1)]
    · simp [hP]
  simp only [e1, Finset.sum_add_distrib]
  have s1 : ∑ h ∈ range (m + 2), P h * P (h + 1) = ∑ h ∈ range m, P h * P (h + 1) := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, vz (m + 1) (by omega), vz (m + 1 + 1) (by omega)]
    simp
  have s2 : ∑ h ∈ range (m + 2), (if 0 < h then P h * P (h - 1) else 0) =
      ∑ h ∈ range m, P h * P (h + 1) := by
    rw [Finset.sum_range_succ', Finset.sum_range_succ, vz (m + 1) (by omega)]
    simp only [Nat.zero_lt_succ, if_true, Nat.add_sub_cancel, lt_irrefl, if_false, zero_mul, add_zero]
    exact Finset.sum_congr rfl (fun x _ => mul_comm _ _)
  have s3 : ∑ k ∈ range m, motzkinTri m k * motzkinTri m (k + 1) = ∑ h ∈ range m, P h * P (h + 1) := by
    rw [← Finset.sum_range_reflect]
    apply Finset.sum_congr rfl
    intro k hk
    have hk' := Finset.mem_range.1 hk
    rw [tri_eq m (m - 1 - k) (k + 1) (by omega), tri_eq m (m - 1 - k + 1) k (by omega), mul_comm]
  rw [s1, s2, s3]
  ring

theorem conj1 : ∀ T W G : ℚ⟦X⟧, T ^ 2 = 1 - 2 * X - 3 * X ^ 2 →
    coeff 0 T = 1 →
    W ^ 2 = 1 - 2 * X ^ 2 - 3 * X ^ 4 →
    coeff 0 W = 1 →
    8 * X ^ 4 * G = (1 - X - T) ^ 2 + 2 * (1 - X ^ 2 - W) →
    coeff 0 G = 1 →
    ∀ n : ℕ, coeff (2 * n + 1) G = (a026940 (n + 1) : ℚ) := by
  intro T W G hT hT0 hW hW0 hG _ n
  -- W is even
  have hWeven : ∀ d, Odd d → coeff d W = 0 := by
    set V := rescale (-1 : ℚ) W with hV
    have hV2 : V ^ 2 = W ^ 2 := by
      rw [hV, ← map_pow, hW]
      simp only [map_sub, map_one, map_mul, map_pow, rescale_X]
      have : (C (-1 : ℚ)) ^ 2 = 1 := by rw [← map_pow]; norm_num
      have h4 : (C (-1 : ℚ)) ^ 4 = 1 := by rw [← map_pow]; norm_num
      rw [mul_pow, mul_pow, this, h4]
      have e2 : rescale (-1 : ℚ) (2 : ℚ⟦X⟧) = 2 := map_ofNat _ 2
      have e3 : rescale (-1 : ℚ) (3 : ℚ⟦X⟧) = 3 := map_ofNat _ 3
      rw [e2, e3]
      ring
    have hu : IsUnit (V + W) := by
      rw [isUnit_iff_constantCoeff, map_add, ← coeff_zero_eq_constantCoeff_apply,
        ← coeff_zero_eq_constantCoeff_apply, hV, coeff_rescale, hW0]
      norm_num
    have hVW : V = W := by
      have : (V - W) * (V + W) = 0 := by linear_combination hV2
      rcases mul_eq_zero.1 this with h | h
      · exact sub_eq_zero.1 h
      · exact absurd h hu.ne_zero
    intro d hd
    have := congrArg (coeff d) hVW
    rw [hV, coeff_rescale, hd.neg_one_pow] at this
    linarith
  -- R = 1 - X - T = X^2 * B0
  set R := 1 - X - T with hR
  have hT0c : constantCoeff T = 1 := by rw [← coeff_zero_eq_constantCoeff_apply]; exact hT0
  have hT1 : coeff 1 T = -1 := by
    have := congrArg (coeff 1) hT
    rw [← map_ofNat C 2, ← map_ofNat C 3, pow_two, coeff_mul, Finset.Nat.antidiagonal_succ] at this
    simp [hT0c, coeff_C_mul, coeff_X_pow, coeff_one] at this
    linarith
  have hdiv : X ^ 2 ∣ R := by
    rw [X_pow_dvd_iff]
    intro d hd
    interval_cases d
    · simp [hR, hT0c]
    · simp [hR, hT1, coeff_X, coeff_one]
  obtain ⟨B0, hB0⟩ := hdiv
  have hRq : R ^ 2 - 2 * (1 - X) * R + 4 * X ^ 2 = 0 := by
    rw [hR]; linear_combination hT
  have hX2 : (X : ℚ⟦X⟧) ^ 2 ≠ 0 := pow_ne_zero _ X_ne_zero
  have hB0q : X ^ 2 * B0 ^ 2 - 2 * (1 - X) * B0 + 4 = 0 := by
    have : X ^ 2 * (X ^ 2 * B0 ^ 2 - 2 * (1 - X) * B0 + 4) = 0 := by
      rw [hB0] at hRq; linear_combination hRq
    exact (mul_eq_zero.1 this).resolve_left hX2
  set B := C (1 / 2 : ℚ) * B0 with hB
  have hC : C (1 / 2 : ℚ) * 2 = (1 : ℚ⟦X⟧) := by
    rw [show (2 : ℚ⟦X⟧) = C (2 : ℚ) from (map_ofNat C 2).symm, ← map_mul]; norm_num
  have hB0B : B0 = 2 * B := by
    rw [hB, ← mul_assoc, mul_comm (2 : ℚ⟦X⟧), hC, one_mul]
  have hBeq : B = 1 + X * B + X ^ 2 * B ^ 2 := by
    rw [hB0B] at hB0q
    have : (4 : ℚ⟦X⟧) * (X ^ 2 * B ^ 2 - (1 - X) * B + 1) = 0 := by linear_combination hB0q
    have h4 : (4 : ℚ⟦X⟧) ≠ 0 := by
      intro h; have := congrArg constantCoeff h; rw [map_ofNat, map_zero] at this; norm_num at this
    linear_combination -(mul_eq_zero.1 this).resolve_left h4
  have hB0c : constantCoeff B = 1 := by
    have := congrArg constantCoeff hBeq
    simp at this
    linarith
  -- generating function of walks from 0
  have gf : ∀ m h, coeff m (X ^ h * B ^ (h + 1)) = (walk m 0 h : ℚ) := by
    intro m
    induction m with
    | zero =>
      intro h
      rcases h with _ | h
      · simp [hB0c, walk]
      · simp [walk, coeff_zero_eq_constantCoeff_apply]
    | succ m ih =>
      intro h
      rw [last m h]
      push_cast
      rcases h with _ | h
      · have e : X ^ 0 * B ^ (0 + 1) =
            1 + X * (X ^ 0 * B ^ (0 + 1) + X ^ (0 + 1) * B ^ (1 + 1)) := by
          linear_combination hBeq
        rw [e, map_add, coeff_succ_X_mul, map_add, ih 0, ih 1]
        simp [coeff_one]
      · have e : X ^ (h + 1) * B ^ (h + 1 + 1) = X * (X ^ h * B ^ (h + 1) +
            X ^ (h + 1) * B ^ (h + 1 + 1) + X ^ (h + 2) * B ^ (h + 2 + 1)) := by
          linear_combination (X ^ (h + 1) * B ^ (h + 1)) * hBeq
        rw [e, coeff_succ_X_mul, map_add, map_add, ih h, ih (h + 1), ih (h + 2)]
        simp
  -- compare coefficients of x^(2n+5)
  have hc := congrArg (coeff (2 * n + 5)) hG
  have l1 : coeff (2 * n + 5) (8 * X ^ 4 * G) = 8 * coeff (2 * n + 1) G := by
    rw [show (8 : ℚ⟦X⟧) * X ^ 4 * G = C (8 : ℚ) * (X ^ 4 * G) by rw [map_ofNat]; ring,
      coeff_C_mul, coeff_X_pow_mul', if_pos (by omega), show 2 * n + 5 - 4 = 2 * n + 1 by omega]
  have l2 : coeff (2 * n + 5) ((1 - X - T) ^ 2 + 2 * (1 - X ^ 2 - W)) =
      4 * coeff (2 * n + 1) (B ^ 2) := by
    have e : (1 - X - T) ^ 2 + 2 * (1 - X ^ 2 - W) =
        C (4 : ℚ) * (X ^ 4 * B ^ 2) + C (2 : ℚ) * (1 - X ^ 2 - W) := by
      rw [← hR, hB0, hB0B]; simp only [map_ofNat]; ring
    rw [e, map_add, coeff_C_mul, coeff_C_mul, coeff_X_pow_mul', if_pos (by omega),
      show 2 * n + 5 - 4 = 2 * n + 1 by omega, map_sub, map_sub, coeff_one, coeff_X_pow,
      hWeven _ ⟨n + 2, by ring⟩]
    simp
  have l3 : coeff (2 * n + 1) (B ^ 2) = (walk ((n + 1) + (n + 1)) 0 1 : ℚ) := by
    rw [← gf, pow_one, show (n + 1) + (n + 1) = 2 * n + 1 + 1 by ring, coeff_succ_X_mul]
  rw [walk_sum] at l3
  rw [l1, l2, l3] at hc
  unfold a026940
  push_cast at hc ⊢
  linarith

/-! Conjecture 2 (Mathar's recurrence) is the parent's merged claim. The proof below is the proof now merged upstream
for oeis-a275207, by @Cameron-Lyons (site receipt 172033, commit d84bfe5, 2026-12-29; earlier proofs by
@caa1982, pull request 34269, and @oneski, pull request 221677), copied with credit and renamed only. -/

theorem dnum (n : ℕ) [n.AtLeastTwo] :
    derivative ℚ (no_index (OfNat.ofNat n) : ℚ⟦X⟧) = 0 := by
  rw [← Nat.cast_ofNat (R := ℚ⟦X⟧)]
  exact Derivation.map_natCast _ n

set_option maxHeartbeats 3500000 in
theorem conj2 : ∀ T W G : ℚ⟦X⟧, T ^ 2 = 1 - 2 * X - 3 * X ^ 2 →
    coeff 0 T = 1 →
    W ^ 2 = 1 - 2 * X ^ 2 - 3 * X ^ 4 →
    coeff 0 W = 1 →
    8 * X ^ 4 * G = (1 - X - T) ^ 2 + 2 * (1 - X ^ 2 - W) →
    coeff 0 G = 1 →
    ∀ n : ℕ, 8 ≤ n →
      (1152 - 372 * (n : ℚ) - 513 * (n : ℚ) ^ 2 - 87 * (n : ℚ) ^ 3) * coeff n G + (-2400 - 260 * (n : ℚ) + 1050 * (n : ℚ) ^ 2 + 290 * (n : ℚ) ^ 3) * coeff (n - 1) G +
        (-900 - 484 * (n : ℚ) + 714 * (n : ℚ) ^ 2 + 298 * (n : ℚ) ^ 3) * coeff (n - 2) G + (3260 * (n : ℚ) + 762 * (n : ℚ) ^ 2 - 1118 * (n : ℚ) ^ 3) * coeff (n - 3) G +
        (1404 - 3616 * (n : ℚ) + 2124 * (n : ℚ) ^ 2 - 272 * (n : ℚ) ^ 3) * coeff (n - 4) G + (-7200 + 10660 * (n : ℚ) - 3402 * (n : ℚ) ^ 2 + 206 * (n : ℚ) ^ 3) * coeff (n - 5) G +
        (-14004 + 15012 * (n : ℚ) - 3762 * (n : ℚ) ^ 2 + 198 * (n : ℚ) ^ 3) * coeff (n - 6) G + (24900 * (n : ℚ) - 13050 * (n : ℚ) ^ 2 + 1614 * (n : ℚ) ^ 3) * coeff (n - 7) G +
        (-36180 + 38916 * (n : ℚ) - 10611 * (n : ℚ) ^ 2 + 855 * (n : ℚ) ^ 3) * coeff (n - 8) G = 0 := by
  intro T W G hT _ hW _ hG _ n hn
  -- Linearize in the two square roots before differentiating.
  have dt := congrArg (derivative ℚ) hT
  have dw := congrArg (derivative ℚ) hW
  simp [Derivation.leibniz, Derivation.leibniz_pow, dnum] at dt dw
  have b : 8*X^4*G + 2*(1-X)*T + 2*W - 4 + 4*X + 4*X^2 = 0 := by
    linear_combination hG + hT
  have a : 2*(1-2*X-3*X^2)*derivative ℚ T + (2+6*X)*T = 0 := by
    linear_combination T*dt - 2*derivative ℚ T*hT
  have c : 2*(1-2*X^2-3*X^4)*derivative ℚ W + (4*X+12*X^3)*W = 0 := by
    linear_combination W*dw - 2*derivative ℚ W*hW
  have b1 := congrArg (derivative ℚ) b
  have b2 := congrArg (derivative ℚ) b1
  have b3 := congrArg (derivative ℚ) b2
  have a1 := congrArg (derivative ℚ) a
  have a2 := congrArg (derivative ℚ) a1
  have c1 := congrArg (derivative ℚ) c
  have c2 := congrArg (derivative ℚ) c1
  simp only [Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul,
    map_add, map_sub, map_zero, Derivation.map_one_eq_zero, Derivation.map_natCast,
    derivative_X, dnum, mul_one, mul_zero, add_zero, zero_add, sub_zero,
    Nat.cast_ofNat, Nat.reduceSub] at b1 b2 b3 a1 a2 c1 c2
  have ode : (855*X^11 + 1614*X^10 + 198*X^9 + 206*X^8 - 272*X^7 - 1118*X^6 + 298*X^5 + 290*X^4 -
        87*X^3) * (derivative ℚ (derivative ℚ (derivative ℚ G))) +
      (12474*X^10 + 25686*X^9 + 396*X^8 + 306*X^7 - 1956*X^6 - 12654*X^5 + 3396*X^4 + 2790*X^3 -
        774*X^2) * (derivative ℚ (derivative ℚ G)) +
      (44064*X^9 + 101916*X^8 - 8748*X^7 - 8016*X^6 - 1092*X^5 - 32772*X^4 + 8748*X^3 + 4920*X^2 -
        972*X) * (derivative ℚ G) +
      (33804*X^8 + 88452*X^7 - 16596*X^6 - 13200*X^5 + 3516*X^4 - 13548*X^3 + 3372*X^2 - 1320*X + 1152) * G =
      5904*X^4 - 708*X^3 - 48*X^2 - 1140*X + 1152 := by
    have nz : (8 : ℚ⟦X⟧) ≠ 0 := by
      intro h
      have hc := congrArg constantCoeff h
      norm_num [map_ofNat] at hc
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 X_ne_zero) nz)
    linear_combination
      (X*(X + 1)*(3*X - 1)*(X^2 + 1)*(3*X^2 - 1)*(95*X^2 + 116*X - 87)) * b3 +
      (-X*(X - 1)*(X^2 + 1)*(3*X^2 - 1)*(95*X^2 + 116*X - 87)) * a2 +
      (X*(X + 1)*(3*X - 1)*(95*X^2 + 116*X - 87)) * c2 +
      (6*(369*X^8 + 1053*X^7 - 330*X^6 - 361*X^5 + 218*X^4 + 127*X^3 - 30*X^2 - 115*X + 45)) * b2 +
      (-6*(123*X^7 + 336*X^6 - 412*X^5 + 329*X^4 - 9*X^3 - 94*X^2 - 70*X + 45)) * a1 +
      (-6*(162*X^4 + 187*X^3 - 27*X^2 - 115*X + 45)) * c1 +
      (-12*X*(369*X^6 + 561*X^5 + 3*X^4 - 158*X^3 + 147*X^2 - 115*X + 45)) * b1 +
      (6*(123*X^6 - 279*X^5 - 225*X^4 + 382*X^3 - 171*X^2 - 115*X + 45)) * a +
      (468*X^3) * c +
      (12*(369*X^6 + 69*X^5 + 213*X^4 + 22*X^3 + 117*X^2 - 115*X + 45)) * b
  have e := congrArg (coeff n) ode
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear * - e
  rcases m with _|_|_|m <;>
    simp (disch := omega) [add_mul, sub_mul, mul_assoc, ← map_ofNat (C : ℚ →+* _),
      coeff_X_pow_mul', coeff_X_pow, coeff_derivative] at e <;>
    simp only [Nat.reduceSubDiff, Nat.cast_add, Nat.cast_ofNat, Nat.cast_zero,
      coeff_zero_eq_constantCoeff_apply] <;>
    linear_combination e

end OMA.P_oeis_a275207_c2

open OMA.P_oeis_a275207_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a275207_c2.main := ⟨conj1, conj2⟩
