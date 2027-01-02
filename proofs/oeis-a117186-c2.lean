import OMAStatements.S_oeis_a117186_c2
import Mathlib

open PowerSeries

namespace OMA.P_oeis_a117186_c2

lemma part1 : ∀ S c G : ℚ⟦X⟧, S ^ 2 = 1 - 4 * X ^ 2 →
    coeff 0 S = 1 →
    2 * X ^ 2 * c = 1 - S →
    G * ((1 - X * c) * S) = (1 + X) * c →
    ∀ n : ℕ, 4 ≤ n →
      (-1 - (n : ℚ)) * coeff n G + (1 + (n : ℚ)) * coeff (n - 1) G +
        (-4 + 6 * (n : ℚ)) * coeff (n - 2) G + (-4 * (n : ℚ)) * coeff (n - 3) G +
        (24 - 8 * (n : ℚ)) * coeff (n - 4) G = 0 := by
  intro S c G h1 _ h2 h3 n hn
  obtain ⟨m, rfl⟩ := le_iff_exists_add'.1 hn
  have hD :
      (4 * X ^ 3 - 8 * X ^ 4 - 16 * X ^ 5 + 32 * X ^ 6) * G =
      2 * X ^ 2 + 2 * X ^ 3 - 8 * X ^ 4 - 8 * X ^ 5 + (-2 * X ^ 2 + 2 * X ^ 3 + 4 * X ^ 4) * S := by
    linear_combination (2 * X ^ 3 - 8 * X ^ 5 + (2 * X ^ 3 - 4 * X ^ 4) * S) * h3 + (X + X ^ 2
      - 4 * X ^ 3 - 4 * X ^ 4 + (X - X ^ 2 - 2 * X ^ 3) * S + (X ^ 2 - 4 * X ^ 4) * S * G
      + (X ^ 2 - 2 * X ^ 3) * S ^ 2 * G) * h2 + (-X + X ^ 2 + 2 * X ^ 3 + (-4 * X ^ 3
      + 8 * X ^ 4) * G + (-X ^ 2 + 2 * X ^ 3) * S * G) * h1
  have e1 := congrArg (d⁄dX ℚ) h1
  have e2 := congrArg (d⁄dX ℚ) hD
  simp [← map_ofNat C] at e1 e2
  simp only [map_ofNat] at e1 e2
  have h :
      d⁄dX ℚ G * (X - X ^ 2 - 6 * X ^ 3 + 4 * X ^ 4 + 8 * X ^ 5) + G * (1 - 2 * X - 8 * X ^ 2
        + 12 * X ^ 3 + 8 * X ^ 4) =
      1 + 2 * X + X ^ 2 := by
    refine mul_left_cancel₀ (a := (X ^ 4 * (-16 + 32 * X + 64 * X ^ 2 - 128 * X ^ 3) : ℚ⟦X⟧))
      (mul_ne_zero (pow_ne_zero _ X_ne_zero) (ne_of_apply_ne constantCoeff (by simp [map_ofNat]))) ?_
    linear_combination (-4 * X ^ 2 + 4 * X ^ 3 + 24 * X ^ 4 - 16 * X ^ 5 - 32 * X ^ 6) * e2
      - (-8 * X + 12 * X ^ 2 + 80 * X ^ 3 - 64 * X ^ 4 - 160 * X ^ 5) * hD + (4 * X ^ 4
      - 8 * X ^ 5 - 12 * X ^ 6 + 16 * X ^ 7 + 16 * X ^ 8) * (S * e1 - 2 * d⁄dX ℚ S * h1)
  have h := congrArg (coeff (m+4)) h
  rcases m with _ | m <;>
  simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X,
    coeff_X, coeff_derivative, ← map_ofNat C] at h ⊢ <;>
  linarith


/-- t n = C(n, n/2) for even n, 0 for odd n. -/
noncomputable def tc (n : ℕ) : ℚ := ((1 + (-1 : ℚ) ^ n) / 2) * (Nat.choose n (n / 2) : ℚ)

noncomputable def T : ℚ⟦X⟧ := PowerSeries.mk tc

noncomputable def E : ℚ⟦X⟧ := PowerSeries.mk fun n => (2 : ℚ) ^ n

lemma tc_even (k : ℕ) : tc (2 * k) = (Nat.centralBinom k : ℚ) := by
  simp [tc, pow_mul, Nat.centralBinom_eq_two_mul_choose]

lemma tc_odd (k : ℕ) : tc (2 * k + 1) = 0 := by
  simp [tc, pow_succ, pow_mul]

lemma tc_rec (n : ℕ) : ((n : ℚ) + 2) * tc (n + 2) = 4 * ((n : ℚ) + 1) * tc n := by
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · have h := Nat.succ_mul_centralBinom_succ k
    have e : 2 * k + 2 = 2 * (k + 1) := by ring
    rw [e, tc_even, tc_even]
    have h' : ((k : ℚ) + 1) * (Nat.centralBinom (k + 1) : ℚ) = 2 * (2 * k + 1) * Nat.centralBinom k := by
      exact_mod_cast h
    push_cast
    linear_combination 2 * h'
  · have e : 2 * k + 1 + 2 = 2 * (k + 1) + 1 := by ring
    rw [e, tc_odd, tc_odd]; ring

lemma E_mul : E * (1 - 2 * X) = 1 := by
  ext n
  rcases n with _ | n
  · simp [E, mul_sub]
  · simp [E, mul_sub, ← mul_assoc, coeff_succ_mul_X, pow_succ, ← map_ofNat C]

/-- derivative relation (1 - 4X^2) T' = 4 X T. -/
lemma T_ode : (1 - 4 * X ^ 2) * d⁄dX ℚ T = 4 * X * T := by
  have e1 : (1 - 4 * X ^ 2) * d⁄dX ℚ T = d⁄dX ℚ T - C (4 : ℚ) * (X * (X * d⁄dX ℚ T)) := by
    rw [map_ofNat]; ring
  have e2 : (4 : ℚ⟦X⟧) * X * T = C (4 : ℚ) * (X * T) := by rw [map_ofNat]; ring
  rw [e1, e2]
  ext n
  rcases n with _ | n
  · simp only [map_sub, coeff_C_mul, coeff_zero_X_mul, coeff_derivative, T, coeff_mk]
    simp [tc]
  · rcases n with _ | n
    · simp [T, coeff_derivative, coeff_succ_X_mul, tc]
      norm_num
    · have h := tc_rec (n + 1)
      simp only [map_sub, coeff_C_mul, coeff_succ_X_mul, coeff_derivative, T, coeff_mk]
      push_cast at h ⊢
      linear_combination h

lemma eq_const_of_deriv {f : ℚ⟦X⟧} (h : d⁄dX ℚ f = 0) : f = C (constantCoeff f) := by
  ext n
  rcases n with _ | n
  · simp
  · have h2 := congrArg (coeff n) h
    rw [coeff_derivative] at h2
    simp only [map_zero] at h2
    rw [coeff_C, if_neg (Nat.succ_ne_zero n)]
    have hn : ((n : ℚ) + 1) ≠ 0 := by positivity
    exact (mul_eq_zero.1 h2).resolve_right hn

lemma T_sq : T ^ 2 * (1 - 4 * X ^ 2) = 1 := by
  have hd : d⁄dX ℚ (T ^ 2 * (1 - 4 * X ^ 2)) = 0 := by
    have h4 : d⁄dX ℚ (1 - 4 * X ^ 2 : ℚ⟦X⟧) = - 8 * X := by
      rw [show (1 - 4 * X ^ 2 : ℚ⟦X⟧) = 1 - C (4 : ℚ) * X ^ 2 by rw [map_ofNat]]
      rw [map_sub, Derivation.map_one_eq_zero, Derivation.leibniz, Derivation.leibniz_pow]
      simp
      rw [show (8 : ℚ⟦X⟧) = C (4 : ℚ) * 2 by rw [map_ofNat]; norm_num]
      ring
    rw [Derivation.leibniz, Derivation.leibniz_pow, h4]
    simp only [smul_eq_mul]
    linear_combination (2 * T) * T_ode
  have h := eq_const_of_deriv hd
  rw [h]
  have : constantCoeff (T ^ 2 * (1 - 4 * X ^ 2)) = 1 := by
    simp [T, tc]
  rw [this, map_one]

lemma S_mul_T {S : ℚ⟦X⟧} (h1 : S ^ 2 = 1 - 4 * X ^ 2) (h0 : coeff 0 S = 1) : S * T = 1 := by
  have hsq : (S * T - 1) * (S * T + 1) = 0 := by
    linear_combination T ^ 2 * h1 + T_sq
  rcases mul_eq_zero.1 hsq with h | h
  · exact sub_eq_zero.1 h
  · exfalso
    have := congrArg (coeff 0) h
    simp [coeff_zero_eq_constantCoeff_apply, T, tc] at this h0
    rw [h0] at this
    norm_num at this

lemma key (S c G : ℚ⟦X⟧) (h1 : S ^ 2 = 1 - 4 * X ^ 2) (h0 : coeff 0 S = 1)
    (h2 : 2 * X ^ 2 * c = 1 - S) (h3 : G * ((1 - X * c) * S) = (1 + X) * c) :
    2 * X * G = (1 + X) * (E - T) := by
  have hST := S_mul_T h1 h0
  have hF2 : (E - T) * S * (1 - 2 * X) = S - (1 - 2 * X) := by
    linear_combination S * E_mul - (1 - 2 * X) * hST
  have hK : (2 * X * (1 - X * c) * S * (1 - 2 * X) : ℚ⟦X⟧) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ X_ne_zero) ?_) ?_) ?_
    · intro h; have := congrArg constantCoeff h; rw [← map_ofNat C] at this; simp at this
    · intro h; have := congrArg constantCoeff h; simp at this
    · intro h; have := congrArg (coeff 0) h; rw [h0] at this; simp at this
    · intro h; have := congrArg constantCoeff h; simp at this
  have hA : 2 * X * G * (2 * X * (1 - X * c) * S * (1 - 2 * X)) = 2 * (1 - 2 * X) * (1 + X) * (1 - S) := by
    linear_combination (4 * X ^ 2 * (1 - 2 * X)) * h3 + (2 * (1 - 2 * X) * (1 + X)) * h2
  have hB : (1 + X) * (E - T) * (2 * X * (1 - X * c) * S * (1 - 2 * X)) = (1 + X) * (2 * X - 1 + S) * (S - (1 - 2 * X)) := by
    linear_combination (2 * X * (1 - X * c) * (1 + X)) * hF2 - ((1 + X) * (S - (1 - 2 * X))) * h2
  refine mul_right_cancel₀ hK ?_
  rw [hA, hB]
  linear_combination (-(1 + X)) * h1

lemma coeff_E_sub_T (n : ℕ) : coeff n (E - T) = 2 * OMA.S_oeis_a117186_c2.a058622 n := by
  simp [E, T, tc, OMA.S_oeis_a117186_c2.a058622]
  ring

lemma part2 : ∀ S c G : ℚ⟦X⟧, S ^ 2 = 1 - 4 * X ^ 2 →
    coeff 0 S = 1 →
    2 * X ^ 2 * c = 1 - S →
    G * ((1 - X * c) * S) = (1 + X) * c →
    ∀ n : ℕ, coeff n G = OMA.S_oeis_a117186_c2.a058622 n + OMA.S_oeis_a117186_c2.a058622 (n + 1) := by
  intro S c G h1 h0 h2 h3 n
  have h := congrArg (coeff (n + 1)) (key S c G h1 h0 h2 h3)
  rw [mul_assoc, show (2 : ℚ⟦X⟧) = C (2 : ℚ) by rw [map_ofNat], coeff_C_mul, coeff_succ_X_mul,
    add_mul, one_mul, map_add, coeff_succ_X_mul, coeff_E_sub_T, coeff_E_sub_T] at h
  linarith

end OMA.P_oeis_a117186_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a117186_c2.main :=
  ⟨OMA.P_oeis_a117186_c2.part1, OMA.P_oeis_a117186_c2.part2⟩
