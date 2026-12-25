import OMAStatements.S_oeis_a144637_integrality_parity

namespace OMA.S_oeis_a144637_integrality_parity.SolK

open PowerSeries

theorem key (B : PowerSeries ℚ) (h0 : constantCoeff B = 0)
    (hB : B = X ^ 2 - 6 * X * B - 3 * B ^ 2 - 36 * B ^ 3) (n : ℕ) :
    coeff (n + 1) B = coeff (n + 1) ((X : PowerSeries ℚ) ^ 2
      - 6 * X * ((trunc (n + 1) B : Polynomial ℚ) : PowerSeries ℚ)
      - 3 * ((trunc (n + 1) B : Polynomial ℚ) : PowerSeries ℚ) ^ 2
      - 36 * ((trunc (n + 1) B : Polynomial ℚ) : PowerSeries ℚ) ^ 3) := by
  set T : PowerSeries ℚ := ((trunc (n + 1) B : Polynomial ℚ) : PowerSeries ℚ) with hT
  have h1 : (X : PowerSeries ℚ) ^ (n + 1) ∣ B - T := by
    rw [X_pow_dvd_iff]
    intro m hm
    rw [map_sub, hT, Polynomial.coeff_coe, coeff_trunc, if_pos hm, sub_self]
  have hT0 : constantCoeff T = 0 := by
    rw [hT, Polynomial.constantCoeff_coe, coeff_trunc, if_pos (Nat.succ_pos n)]
    rw [← coeff_zero_eq_constantCoeff_apply] at h0
    exact h0
  have h2 : (X : PowerSeries ℚ) ∣ (-6 * X - 3 * (B + T) - 36 * (B ^ 2 + B * T + T ^ 2)) := by
    rw [X_dvd_iff]
    simp [h0, hT0]
  have h3 : (X : PowerSeries ℚ) ^ (n + 2) ∣ (B - T) * (-6 * X - 3 * (B + T) - 36 * (B ^ 2 + B * T + T ^ 2)) := by
    rw [pow_succ]; exact mul_dvd_mul h1 h2
  rw [X_pow_dvd_iff] at h3
  have h4 := h3 (n + 1) (by omega)
  have e : (B - T) * (-6 * X - 3 * (B + T) - 36 * (B ^ 2 + B * T + T ^ 2)) =
      (X ^ 2 - 6 * X * B - 3 * B ^ 2 - 36 * B ^ 3) - (X ^ 2 - 6 * X * T - 3 * T ^ 2 - 36 * T ^ 3) := by ring
  rw [e, map_sub, ← hB, sub_eq_zero] at h4
  exact h4


theorem zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  revert x; decide

theorem pow_comb (n : ℕ) (P2 : Polynomial (ZMod 2))
    (hP2 : ∀ j, j ≤ n → (P2.coeff j = 1 ↔ ∃ k : ℕ, 1 ≤ k ∧ j = 2 ^ k)) :
    ((Polynomial.X : Polynomial (ZMod 2)) ^ 2 + P2 ^ 2).coeff (n + 1) = 1 ↔
      ∃ k : ℕ, 1 ≤ k ∧ n + 1 = 2 ^ k := by
  rw [← ZMod.expand_card P2, Polynomial.coeff_add, Polynomial.coeff_expand (by norm_num),
    Polynomial.coeff_X_pow]
  by_cases h2 : n + 1 = 2
  · have hn : n = 1 := by omega
    subst hn
    have h1 : ¬ P2.coeff 1 = 1 := by
      rw [hP2 1 le_rfl]
      rintro ⟨k, hk, hk2⟩
      have : 2 ≤ 2 ^ k := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
      omega
    have h0 : P2.coeff 1 = 0 := by rcases zmod2_cases (P2.coeff 1) with h | h <;> simp_all
    simp [h0]
    exact ⟨1, le_rfl, rfl⟩
  · rw [if_neg h2, zero_add]
    by_cases hd : 2 ∣ n + 1
    · rw [if_pos hd, hP2 _ (by omega)]
      obtain ⟨c, hc⟩ := hd
      rw [hc, Nat.mul_div_cancel_left _ (by norm_num)]
      constructor
      · rintro ⟨k, hk, hk2⟩
        exact ⟨k + 1, by omega, by rw [pow_succ, hk2]; ring⟩
      · rintro ⟨k, hk, hk2⟩
        obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        refine ⟨j, ?_, ?_⟩
        · rcases Nat.eq_zero_or_pos j with h | h
          · subst h; simp at hk2; omega
          · omega
        · rw [pow_succ] at hk2; omega
    · rw [if_neg hd]
      simp only [zero_ne_one, false_iff]
      rintro ⟨k, hk, hk2⟩
      apply hd
      rw [hk2]
      exact dvd_pow_self 2 (by omega)


theorem two_zero : (2 : Polynomial (ZMod 2)) = 0 := by
  have := CharP.cast_eq_zero (Polynomial (ZMod 2)) 2
  exact_mod_cast this

theorem claim (B : PowerSeries ℚ) (h0 : constantCoeff B = 0)
    (hB : B = X ^ 2 - 6 * X * B - 3 * B ^ 2 - 36 * B ^ 3) (n : ℕ) :
    ∃ P : Polynomial ℤ, P.map (Int.castRingHom ℚ) = trunc (n + 1) B ∧
      ∀ i, i ≤ n → (Odd (P.coeff i) ↔ ∃ k : ℕ, 1 ≤ k ∧ i = 2 ^ k) := by
  induction n with
  | zero =>
    refine ⟨0, ?_, ?_⟩
    · rw [Polynomial.map_zero]
      ext i
      rw [Polynomial.coeff_zero, coeff_trunc]
      split_ifs with h
      · have : i = 0 := by omega
        subst this
        rw [coeff_zero_eq_constantCoeff_apply, h0]
      · rfl
    · intro i hi
      have : i = 0 := by omega
      subst this
      simp only [Polynomial.coeff_zero, Int.not_odd_zero, false_iff]
      rintro ⟨k, hk, hk2⟩
      have := pow_pos (show 0 < 2 by norm_num) k
      omega
  | succ n ih =>
    obtain ⟨P, hP, hpar⟩ := ih
    set Q : Polynomial ℤ := Polynomial.X ^ 2 - 6 * Polynomial.X * P - 3 * P ^ 2 - 36 * P ^ 3 with hQ
    have hk := key B h0 hB n
    rw [← hP] at hk
    have hcoe : ((X : PowerSeries ℚ) ^ 2
      - 6 * X * ((P.map (Int.castRingHom ℚ) : Polynomial ℚ) : PowerSeries ℚ)
      - 3 * ((P.map (Int.castRingHom ℚ) : Polynomial ℚ) : PowerSeries ℚ) ^ 2
      - 36 * ((P.map (Int.castRingHom ℚ) : Polynomial ℚ) : PowerSeries ℚ) ^ 3) =
        ((Q.map (Int.castRingHom ℚ) : Polynomial ℚ) : PowerSeries ℚ) := by
      rw [show ((Q.map (Int.castRingHom ℚ) : Polynomial ℚ) : PowerSeries ℚ) =
        Polynomial.coeToPowerSeries.ringHom (Q.map (Int.castRingHom ℚ)) from rfl]
      simp only [hQ, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
        Polynomial.map_ofNat, map_sub, map_mul, map_pow, map_ofNat]
      simp only [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X]
    rw [hcoe, Polynomial.coeff_coe, Polynomial.coeff_map] at hk
    have hPn : P.coeff (n + 1) = 0 := by
      have h := congrArg (fun p => Polynomial.coeff p (n + 1)) hP
      simp only [Polynomial.coeff_map, coeff_trunc, lt_irrefl, if_false] at h
      simpa [eq_intCast] using h
    refine ⟨P + Polynomial.monomial (n + 1) (Q.coeff (n + 1)), ?_, ?_⟩
    · rw [trunc_succ, Polynomial.map_add, hP, Polynomial.map_monomial, hk]
    · intro i hi
      rw [Polynomial.coeff_add, Polynomial.coeff_monomial]
      by_cases hin : i = n + 1
      · subst hin
        rw [if_pos rfl, hPn, zero_add, ← ZMod.intCast_eq_one_iff_odd]
        have hmap : (Q.coeff (n + 1) : ZMod 2) =
            ((Polynomial.X : Polynomial (ZMod 2)) ^ 2 + (P.map (Int.castRingHom (ZMod 2))) ^ 2).coeff (n + 1) := by
          have e : Q.map (Int.castRingHom (ZMod 2)) =
              (Polynomial.X : Polynomial (ZMod 2)) ^ 2 + (P.map (Int.castRingHom (ZMod 2))) ^ 2 := by
            simp only [hQ, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
              Polynomial.map_ofNat]
            linear_combination (-(3 * Polynomial.X * P.map (Int.castRingHom (ZMod 2))
              + 2 * (P.map (Int.castRingHom (ZMod 2))) ^ 2
              + 18 * (P.map (Int.castRingHom (ZMod 2))) ^ 3)) * two_zero
          rw [← e, Polynomial.coeff_map]
          rfl
        rw [hmap]
        apply pow_comb
        intro j hj
        rw [Polynomial.coeff_map, eq_intCast, ZMod.intCast_eq_one_iff_odd]
        exact hpar j hj
      · rw [if_neg (Ne.symm hin), add_zero]
        exact hpar i (by omega)

end OMA.S_oeis_a144637_integrality_parity.SolK

open OMA.S_oeis_a144637_integrality_parity.SolK in
theorem OMA.solution : type_of% @OMA.S_oeis_a144637_integrality_parity.main := by
  intro A hA0 hA n hn
  set B : PowerSeries ℚ := PowerSeries.C (1 / 18 : ℚ) * PowerSeries.rescale (6 : ℚ) A with hBdef
  have hcB : ∀ i, PowerSeries.coeff i B = 6 ^ i * PowerSeries.coeff i A / 18 := by
    intro i
    rw [hBdef, PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale]
    ring
  have h0 : PowerSeries.constantCoeff B = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hcB, hA0]
    ring
  have h18 : PowerSeries.rescale (6 : ℚ) A = 18 * B := by
    rw [hBdef, ← mul_assoc, ← map_ofNat PowerSeries.C 18, ← map_mul]
    norm_num
  have h1 := congrArg (PowerSeries.rescale (6 : ℚ)) hA
  simp only [map_add, map_mul, map_pow, map_ofNat, PowerSeries.rescale_X, map_one, h18] at h1
  have hC6 : PowerSeries.C (6 : ℚ) = 6 := map_ofNat _ 6
  clear_value B
  have hne : (324 : PowerSeries ℚ) ≠ 0 := by
    intro h
    have := congrArg (PowerSeries.coeff 0) h
    rw [← map_ofNat PowerSeries.C 324, PowerSeries.coeff_C] at this
    norm_num at this
  have hB : B = PowerSeries.X ^ 2 - 6 * PowerSeries.X * B - 3 * B ^ 2 - 36 * B ^ 3 := by
    have h2 : (324 : PowerSeries ℚ) * (B - (PowerSeries.X ^ 2 - 6 * PowerSeries.X * B - 3 * B ^ 2
        - 36 * B ^ 3)) = 0 := by
      linear_combination h1
    rcases mul_eq_zero.mp h2 with h | h
    · exact absurd h hne
    · exact sub_eq_zero.mp h
  obtain ⟨P, hP, hpar⟩ := claim B h0 hB n
  refine ⟨P.coeff n, ?_, hpar n le_rfl⟩
  rw [← hcB]
  have := congrArg (fun p => Polynomial.coeff p n) hP
  simp only [Polynomial.coeff_map, PowerSeries.coeff_trunc, if_pos (Nat.lt_succ_self n), eq_intCast] at this
  exact this.symm
