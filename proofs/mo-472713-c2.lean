import OMAStatements.S_mo_472713_c2

/-!
# Proof of `mo-472713-c2`: Mestre's cubic curve and `Y^2 = X^3 + 16 D`

Source: https://mathoverflow.net/questions/472713
Credit: @pankajarm, @zarnab222-dev

Prior edition credits:
- Parent statement `statements/mo-472713.lean` (PR #135946): @zarnab222-dev.
- Parent proof `proofs/mo-472713.lean` (PR #178905): @pankajarm (adapted below
  in `MO472713Parent` for Conjunct 1).
- This completing edition `mo-472713-c2` (Mestre points, explicit birational
  equivalence with `Y^2 = X^3 + 16 D`, and non-isomorphism with `Y^2 = X^3 - 16 D`):
  @pankajarm.
-/

open OMA.S_mo_472713_c2
open Polynomial

namespace MO472713Parent

private lemma quad_cube_coeffs {K : Type} [Field K] (b c : K) :
    let g : K[X] := X ^ 2 + C b * X + C c
    g.Monic ∧ g.natDegree = 2 ∧
    (g ^ 3).natDegree = 6 ∧
    (g ^ 3).coeff 6 = 1 ∧
    (g ^ 3).coeff 5 = 3 * b ∧
    (g ^ 3).coeff 4 = 3 * b ^ 2 + 3 * c := by
  intro g
  have hdeg1 : (C b * X + C c).natDegree < (X ^ 2 : K[X]).natDegree := by
    rw [natDegree_X_pow]
    have h1 : (C b * X).natDegree ≤ 1 := le_trans (natDegree_C_mul_le b X) (by simp)
    have h2 : (C c).natDegree = 0 := natDegree_C c
    have h3 := natDegree_add_le (C b * X) (C c)
    omega
  have hdeg1_deg : (C b * X + C c).degree < (X ^ 2 : K[X]).degree := by
    by_cases h0 : C b * X + C c = 0
    · rw [h0, degree_zero, degree_X_pow]; exact WithBot.bot_lt_coe 2
    · rw [degree_eq_natDegree h0, degree_X_pow]
      exact WithBot.coe_lt_coe.mpr (by simpa [natDegree_X_pow] using hdeg1)
  have hmon : g.Monic := by
    have heq : g = X ^ 2 + (C b * X + C c) := by dsimp [g]; ring
    rw [heq]
    exact (monic_X_pow 2).add_of_left hdeg1_deg
  have hdeg : g.natDegree = 2 := by
    have heq : g = X ^ 2 + (C b * X + C c) := by dsimp [g]; ring
    rw [heq, natDegree_add_eq_left_of_natDegree_lt hdeg1, natDegree_X_pow]
  have hdeg3 : (g ^ 3).natDegree = 6 := by
    rw [hmon.natDegree_pow, hdeg]
  have hexp : g ^ 3 = X ^ 6 + C (3 * b) * X ^ 5 + C (3 * b ^ 2 + 3 * c) * X ^ 4 +
      C (b ^ 3 + 6 * b * c) * X ^ 3 + C (3 * b ^ 2 * c + 3 * c ^ 2) * X ^ 2 +
      C (3 * b * c ^ 2) * X + C (c ^ 3) := by
    dsimp [g]
    simp only [map_add, map_mul, map_pow, map_ofNat]
    ring
  refine ⟨hmon, hdeg, hdeg3, ?_, ?_, ?_⟩
  · rw [hexp]; simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_C, coeff_X]; norm_num
  · rw [hexp]; simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_C, coeff_X]; norm_num
  · rw [hexp]; simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_C, coeff_X]; norm_num

private lemma eq_quad_of_monic_deg_two {K : Type} [Field K] {g : K[X]}
    (hmon : g.Monic) (hdeg : g.natDegree = 2) :
    g = X ^ 2 + C (g.coeff 1) * X + C (g.coeff 0) := by
  ext n
  have hlead : g.coeff 2 = 1 := by
    rw [← hdeg]
    exact hmon.leadingCoeff
  rcases n with _ | _ | _ | k
  · simp [coeff_X_pow]
  · simp [coeff_X_pow]
  · simp [coeff_X_pow, hlead]
  · have hgt : g.natDegree < k + 3 := by omega
    have hg0 : g.coeff (k + 3) = 0 := coeff_eq_zero_of_natDegree_lt hgt
    simp [hg0, coeff_X_pow]

lemma parent_decomp (K : Type) [Field K] [CharZero K] (p : K[X]) (hp_mon : p.Monic)
    (hp_deg : p.natDegree = 6) :
    ∃! g : K[X], g.Monic ∧ g.natDegree = 2 ∧ (p - g ^ 3).natDegree ≤ 3 := by
  set b : K := p.coeff 5 / 3
  set c : K := (p.coeff 4 - 3 * b ^ 2) / 3
  set g0 : Polynomial K := Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c
  have h3 : (3 : K) ≠ 0 := by norm_num
  obtain ⟨hg0_mon, hg0_deg, hg0_deg3, hg0_c6, hg0_c5, hg0_c4⟩ := quad_cube_coeffs b c
  refine ⟨g0, ⟨hg0_mon, hg0_deg, ?_⟩, ?_⟩
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro N hN
    rw [Polynomial.coeff_sub]
    have hp6 : p.coeff 6 = 1 := by rw [← hp_deg]; exact hp_mon.leadingCoeff
    rcases (show N = 4 ∨ N = 5 ∨ N = 6 ∨ 6 < N by omega) with rfl | rfl | rfl | hgt
    · rw [hg0_c4]; dsimp [c]; field_simp; ring
    · rw [hg0_c5]; dsimp [b]; field_simp; ring
    · rw [hp6, hg0_c6, sub_self]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < N),
        Polynomial.coeff_eq_zero_of_natDegree_lt (by dsimp [g0]; omega : (g0 ^ 3).natDegree < N),
        sub_self]
  · rintro g ⟨hg_mon, hg_deg, hdiff⟩
    have hg_eq := eq_quad_of_monic_deg_two hg_mon hg_deg
    obtain ⟨_, _, _, _, hc5, hc4⟩ := quad_cube_coeffs (g.coeff 1) (g.coeff 0)
    have hsub5 : (p - g ^ 3).coeff 5 = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : (p - g ^ 3).natDegree < 5)
    have hsub4 : (p - g ^ 3).coeff 4 = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : (p - g ^ 3).natDegree < 4)
    rw [Polynomial.coeff_sub, hg_eq, hc5, sub_eq_zero] at hsub5
    rw [Polynomial.coeff_sub, hg_eq, hc4, sub_eq_zero] at hsub4
    have hb_eq : g.coeff 1 = b := by
      dsimp [b]
      rw [eq_div_iff h3]
      linear_combination -hsub5
    have hc_eq : g.coeff 0 = c := by
      dsimp [c]
      rw [eq_div_iff h3, ← hb_eq]
      linear_combination -hsub4
    rw [hg_eq, hb_eq, hc_eq]

end MO472713Parent

namespace MO472713Weierstrass

lemma mestre_points (K : Type) [Field K] (p g : K[X]) (x : K) (hx : p.eval x = 0) :
    (g.eval x) ^ 3 + (p - g ^ 3).eval x = 0 := by
  simp [eval_sub, eval_pow, hx]

lemma cubicDisc_eq_depressed {K : Type} [Field K] [CharZero K] (a₂ a₁ a₀ : K) :
    cubicDisc a₂ a₁ a₀ = -4 * depressedP a₂ a₁ ^ 3 - 27 * depressedQ a₂ a₁ a₀ ^ 2 := by
  dsimp only [cubicDisc, depressedP, depressedQ]
  ring

lemma depressed_cubic_eq {K : Type} [Field K] [CharZero K] (a₂ a₁ a₀ x y : K) :
    y ^ 3 + x ^ 3 + a₂ * x ^ 2 + a₁ * x + a₀ =
      y ^ 3 + (x + a₂ / 3) ^ 3 + depressedP a₂ a₁ * (x + a₂ / 3) + depressedQ a₂ a₁ a₀ := by
  dsimp only [depressedP, depressedQ]
  ring

lemma forward_birational {K : Type} [Field K] [CharZero K] (a₂ a₁ a₀ x y : K)
    (hcurve : y ^ 3 + x ^ 3 + a₂ * x ^ 2 + a₁ * x + a₀ = 0)
    (hV : (x + a₂ / 3) + y ≠ 0)
    (hF : mestreOpenPoly a₂ a₁ a₀ x y ≠ 0) :
    let P := mestreToWeierstrass a₂ a₁ a₀ x y
    P.2 ^ 2 = P.1 ^ 3 + 16 * cubicDisc a₂ a₁ a₀ ∧
    weierstrassDen1 a₂ a₁ a₀ P.1 ≠ 0 ∧
    weierstrassDen2 a₂ a₁ a₀ P.1 P.2 ≠ 0 ∧
    weierstrassToMestre a₂ a₁ a₀ P.1 P.2 = (x, y) := by
  intro P
  set p := depressedP a₂ a₁
  set q := depressedQ a₂ a₁ a₀
  set u := x + a₂ / 3
  set V := u + y
  set F := -p ^ 4 + 3 * p ^ 3 * u * y + 3 * p ^ 3 * y ^ 2 + 3 * p ^ 2 * q * u +
    3 * p ^ 2 * q * y + 9 * q ^ 2 * u ^ 2 + 18 * q ^ 2 * u * y + 9 * q ^ 2 * y ^ 2
  have hFne : F ≠ 0 := hF
  have hcub : y ^ 3 + u ^ 3 + p * u + q = 0 := by
    rw [← depressed_cubic_eq a₂ a₁ a₀ x y]
    exact hcurve
  have hD : cubicDisc a₂ a₁ a₀ = -4 * p ^ 3 - 27 * q ^ 2 :=
    cubicDisc_eq_depressed a₂ a₁ a₀
  have hP1 : P.1 = 4 * (p ^ 2 + p * u ^ 2 - p * u * y - 2 * p * y ^ 2 -
      3 * q * u - 3 * q * y) / V ^ 2 := rfl
  have hP2 : P.2 = 4 * (2 * p ^ 3 - 6 * p ^ 2 * u * y - 6 * p ^ 2 * y ^ 2 -
      12 * p * q * u - 12 * p * q * y - 9 * q * u ^ 3 - 9 * q * u ^ 2 * y +
      9 * q * u * y ^ 2 + 9 * q * y ^ 3) / V ^ 3 := rfl
  have hd1_eq : weierstrassDen1 a₂ a₁ a₀ P.1 = 4 * F / V ^ 2 := by
    change -P.1 * p ^ 2 + 4 * p ^ 3 + 36 * q ^ 2 = 4 * F / V ^ 2
    rw [hP1]
    field_simp [hV]
    dsimp only [V, F]
    ring
  have hd2_eq : weierstrassDen2 a₂ a₁ a₀ P.1 P.2 = -8 * F / V ^ 3 := by
    change 6 * P.1 * q + P.2 * p + 12 * p * q = -8 * F / V ^ 3
    rw [hP1, hP2]
    field_simp [hV]
    dsimp only [V, F]
    ring
  have hd1_ne : weierstrassDen1 a₂ a₁ a₀ P.1 ≠ 0 := by
    rw [hd1_eq]
    exact div_ne_zero (mul_ne_zero (by norm_num) hFne) (pow_ne_zero 2 hV)
  have hd2_ne : weierstrassDen2 a₂ a₁ a₀ P.1 P.2 ≠ 0 := by
    rw [hd2_eq]
    exact div_ne_zero (mul_ne_zero (by norm_num) hFne) (pow_ne_zero 3 hV)
  refine ⟨?_, hd1_ne, hd2_ne, ?_⟩
  · rw [hP1, hP2, hD]
    field_simp [hV]
    dsimp only [V]
    linear_combination (192 * (u + y) * F) * hcub
  · have hden : (4 * F / V ^ 2) * (-8 * F / V ^ 3) ≠ 0 :=
      mul_ne_zero (div_ne_zero (mul_ne_zero (by norm_num) hFne) (pow_ne_zero 2 hV))
        (div_ne_zero (mul_ne_zero (by norm_num) hFne) (pow_ne_zero 3 hV))
    apply Prod.ext
    · change -(-12 * P.1 ^ 2 * p * q ^ 2 - P.1 * P.2 * p ^ 2 * q - 8 * P.1 * p ^ 5 -
          84 * P.1 * p ^ 2 * q ^ 2 - 8 * P.2 * p ^ 3 * q - 36 * P.2 * q ^ 3 + 32 * p ^ 6 +
          384 * p ^ 3 * q ^ 2 + 1296 * q ^ 4) /
          (weierstrassDen1 a₂ a₁ a₀ P.1 * weierstrassDen2 a₂ a₁ a₀ P.1 P.2) - a₂ / 3 = x
      rw [hd1_eq, hd2_eq, hP1, hP2, sub_eq_iff_eq_add]
      change _ = u
      rw [div_eq_iff hden]
      field_simp [hV]
      dsimp only [V]
      linear_combination (-32 * p ^ 3 * F) * hcub
    · change (-2 * P.1 ^ 2 * p ^ 4 - 12 * P.1 ^ 2 * p * q ^ 2 - P.1 * P.2 * p ^ 2 * q +
          8 * P.1 * p ^ 5 + 60 * P.1 * p ^ 2 * q ^ 2 - 8 * P.2 * p ^ 3 * q - 36 * P.2 * q ^ 3 -
          192 * p ^ 3 * q ^ 2 - 1296 * q ^ 4) /
          (weierstrassDen1 a₂ a₁ a₀ P.1 * weierstrassDen2 a₂ a₁ a₀ P.1 P.2) = y
      rw [hd1_eq, hd2_eq, hP1, hP2, div_eq_iff hden]
      field_simp [hV]
      dsimp only [V]
      linear_combination (32 * p ^ 3 * F) * hcub

lemma backward_birational {K : Type} [Field K] [CharZero K] (a₂ a₁ a₀ X Y : K)
    (hweier : Y ^ 2 = X ^ 3 + 16 * cubicDisc a₂ a₁ a₀)
    (hd1 : weierstrassDen1 a₂ a₁ a₀ X ≠ 0)
    (hd2 : weierstrassDen2 a₂ a₁ a₀ X Y ≠ 0) :
    let Q := weierstrassToMestre a₂ a₁ a₀ X Y
    Q.2 ^ 3 + Q.1 ^ 3 + a₂ * Q.1 ^ 2 + a₁ * Q.1 + a₀ = 0 ∧
    (Q.1 + a₂ / 3) + Q.2 ≠ 0 ∧
    mestreOpenPoly a₂ a₁ a₀ Q.1 Q.2 ≠ 0 ∧
    mestreToWeierstrass a₂ a₁ a₀ Q.1 Q.2 = (X, Y) := by
  intro Q
  set p := depressedP a₂ a₁
  set q := depressedQ a₂ a₁ a₀
  set d₁ := weierstrassDen1 a₂ a₁ a₀ X
  set d₂ := weierstrassDen2 a₂ a₁ a₀ X Y
  have hd12 : d₁ * d₂ ≠ 0 := mul_ne_zero hd1 hd2
  have hD : cubicDisc a₂ a₁ a₀ = -4 * p ^ 3 - 27 * q ^ 2 :=
    cubicDisc_eq_depressed a₂ a₁ a₀
  have hw : Y ^ 2 - X ^ 3 - 16 * (-4 * p ^ 3 - 27 * q ^ 2) = 0 := by
    rw [← hD, hweier]
    ring
  set u_num := -(-12 * X ^ 2 * p * q ^ 2 - X * Y * p ^ 2 * q - 8 * X * p ^ 5 -
    84 * X * p ^ 2 * q ^ 2 - 8 * Y * p ^ 3 * q - 36 * Y * q ^ 3 + 32 * p ^ 6 +
    384 * p ^ 3 * q ^ 2 + 1296 * q ^ 4)
  set y_num := -2 * X ^ 2 * p ^ 4 - 12 * X ^ 2 * p * q ^ 2 - X * Y * p ^ 2 * q +
    8 * X * p ^ 5 + 60 * X * p ^ 2 * q ^ 2 - 8 * Y * p ^ 3 * q - 36 * Y * q ^ 3 -
    192 * p ^ 3 * q ^ 2 - 1296 * q ^ 4
  have hd1_def : d₁ = -X * p ^ 2 + 4 * p ^ 3 + 36 * q ^ 2 := rfl
  have hd2_def : d₂ = 6 * X * q + Y * p + 12 * p * q := rfl
  have hQ1 : Q.1 + a₂ / 3 = u_num / (d₁ * d₂) := by
    change u_num / (d₁ * d₂) - a₂ / 3 + a₂ / 3 = u_num / (d₁ * d₂)
    ring
  have hQ2 : Q.2 = y_num / (d₁ * d₂) := rfl
  have hsum_num : u_num + y_num = -2 * d₁ ^ 2 := by
    rw [hd1_def]
    dsimp only [u_num, y_num]
    ring
  have hV_eq : (Q.1 + a₂ / 3) + Q.2 = -2 * d₁ / d₂ := by
    rw [hQ1, hQ2, ← add_div, hsum_num]
    field_simp [hd1, hd2]
  have hV_ne : (Q.1 + a₂ / 3) + Q.2 ≠ 0 := by
    rw [hV_eq]
    exact div_ne_zero (mul_ne_zero (by norm_num) hd1) hd2
  have hF_eq : mestreOpenPoly a₂ a₁ a₀ Q.1 Q.2 = d₁ ^ 3 / d₂ ^ 2 := by
    change -p ^ 4 + 3 * p ^ 3 * (Q.1 + a₂ / 3) * Q.2 + 3 * p ^ 3 * Q.2 ^ 2 +
      3 * p ^ 2 * q * (Q.1 + a₂ / 3) + 3 * p ^ 2 * q * Q.2 +
      9 * q ^ 2 * (Q.1 + a₂ / 3) ^ 2 + 18 * q ^ 2 * (Q.1 + a₂ / 3) * Q.2 +
      9 * q ^ 2 * Q.2 ^ 2 = d₁ ^ 3 / d₂ ^ 2
    rw [hQ1, hQ2]
    field_simp [hd1, hd2]
    rw [hd1_def, hd2_def]
    dsimp only [u_num, y_num]
    linear_combination (-p ^ 6 * (-X * p ^ 2 + 4 * p ^ 3 + 36 * q ^ 2) ^ 2) * hw
  have hF_ne : mestreOpenPoly a₂ a₁ a₀ Q.1 Q.2 ≠ 0 := by
    rw [hF_eq]
    exact div_ne_zero (pow_ne_zero 3 hd1) (pow_ne_zero 2 hd2)
  refine ⟨?_, hV_ne, hF_ne, ?_⟩
  · rw [depressed_cubic_eq, hQ1, hQ2]
    change (y_num / (d₁ * d₂)) ^ 3 + (u_num / (d₁ * d₂)) ^ 3 +
      p * (u_num / (d₁ * d₂)) + q = 0
    field_simp [hd1, hd2]
    rw [hd1_def, hd2_def]
    dsimp only [u_num, y_num]
    linear_combination
      (-4 * (-X * p ^ 2 + 4 * p ^ 3 + 36 * q ^ 2) ^ 2 *
        (-2 * X * p ^ 8 - 36 * X * p ^ 5 * q ^ 2 - 162 * X * p ^ 2 * q ^ 4 -
          3 * Y * p ^ 6 * q - 18 * Y * p ^ 3 * q ^ 3 + 8 * p ^ 9 +
          108 * p ^ 6 * q ^ 2 + 648 * p ^ 3 * q ^ 4 + 1944 * q ^ 6)) * hw
  · apply Prod.ext
    · change 4 * (p ^ 2 + p * (Q.1 + a₂ / 3) ^ 2 - p * (Q.1 + a₂ / 3) * Q.2 -
          2 * p * Q.2 ^ 2 - 3 * q * (Q.1 + a₂ / 3) - 3 * q * Q.2) /
          ((Q.1 + a₂ / 3) + Q.2) ^ 2 = X
      rw [hV_eq, hQ1, hQ2]
      field_simp [hd1, hd2]
      rw [hd1_def, hd2_def]
      dsimp only [u_num, y_num]
      linear_combination (4 * p ^ 4 * (-X * p ^ 2 + 4 * p ^ 3 + 36 * q ^ 2) ^ 2) * hw
    · change 4 * (2 * p ^ 3 - 6 * p ^ 2 * (Q.1 + a₂ / 3) * Q.2 - 6 * p ^ 2 * Q.2 ^ 2 -
          12 * p * q * (Q.1 + a₂ / 3) - 12 * p * q * Q.2 -
          9 * q * (Q.1 + a₂ / 3) ^ 3 - 9 * q * (Q.1 + a₂ / 3) ^ 2 * Q.2 +
          9 * q * (Q.1 + a₂ / 3) * Q.2 ^ 2 + 9 * q * Q.2 ^ 3) /
          ((Q.1 + a₂ / 3) + Q.2) ^ 3 = Y
      rw [hV_eq, hQ1, hQ2]
      field_simp [hd1, hd2]
      rw [hd1_def, hd2_def]
      dsimp only [u_num, y_num]
      linear_combination
        (-8 * p ^ 3 * (-X * p ^ 2 + 4 * p ^ 3 + 36 * q ^ 2) ^ 3 *
          (Y * p ^ 3 + 36 * p ^ 3 * q + 216 * q ^ 3)) * hw

lemma weierstrass_sign_iso_iff (K : Type) [Field K] [CharZero K] (D : K) (hD : D ≠ 0) :
    (∃ C : WeierstrassCurve.VariableChange K,
      C • ({ a₁ := 0, a₂ := 0, a₃ := 0, a₄ := 0, a₆ := 16 * D } : WeierstrassCurve K) =
        { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := 0, a₆ := -16 * D }) ↔
      ∃ u : Kˣ, (u : K) ^ 6 = -1 := by
  constructor
  · rintro ⟨C, hC⟩
    have ha1 := congrArg WeierstrassCurve.a₁ hC
    have ha2 := congrArg WeierstrassCurve.a₂ hC
    have ha3 := congrArg WeierstrassCurve.a₃ hC
    have ha6 := congrArg WeierstrassCurve.a₆ hC
    simp only [WeierstrassCurve.variableChange_def, zero_add, sub_zero, mul_zero,
      add_zero] at ha1 ha2 ha3 ha6
    have hu_inv : (↑(C.u⁻¹) : K) ≠ 0 := Units.ne_zero C.u⁻¹
    have hs : C.s = 0 := by
      have h2s : 2 * C.s = 0 := (mul_eq_zero.mp ha1).resolve_left hu_inv
      exact (mul_eq_zero.mp h2s).resolve_left (by norm_num)
    rw [hs] at ha2
    have hr : C.r = 0 := by
      have h3r : 3 * C.r = 0 := (mul_eq_zero.mp (by simpa using ha2)).resolve_left (pow_ne_zero 2 hu_inv)
      exact (mul_eq_zero.mp h3r).resolve_left (by norm_num)
    have ht : C.t = 0 := by
      have h2t : 2 * C.t = 0 := (mul_eq_zero.mp ha3).resolve_left (pow_ne_zero 3 hu_inv)
      exact (mul_eq_zero.mp h2t).resolve_left (by norm_num)
    rw [hr, ht] at ha6
    simp only [zero_pow (by norm_num : 3 ≠ 0), zero_pow (by norm_num : 2 ≠ 0),
      add_zero, sub_zero] at ha6
    refine ⟨C.u, ?_⟩
    have hmul : (C.u : K) ^ 6 * ((↑(C.u⁻¹) : K) ^ 6 * (16 * D)) = (C.u : K) ^ 6 * (-16 * D) :=
      congrArg ((C.u : K) ^ 6 * ·) ha6
    have hcancel : (C.u : K) ^ 6 * (↑(C.u⁻¹) : K) ^ 6 = 1 := by
      rw [← mul_pow, Units.mul_inv, one_pow]
    rw [← mul_assoc, hcancel, one_mul] at hmul
    have h16D : (16 * D : K) ≠ 0 := mul_ne_zero (by norm_num) hD
    have hfinal : ((C.u : K) ^ 6 + 1) * (16 * D) = 0 := by
      linear_combination hmul
    have hsum := (mul_eq_zero.mp hfinal).resolve_right h16D
    linear_combination hsum
  · rintro ⟨u, hu⟩
    refine ⟨⟨u, 0, 0, 0⟩, ?_⟩
    rw [WeierstrassCurve.variableChange_def]
    ext <;> dsimp only <;> simp only [mul_zero, add_zero, sub_zero,
      zero_pow (by norm_num : 2 ≠ 0), zero_pow (by norm_num : 3 ≠ 0)]
    have hcancel : (u : K) ^ 6 * (↑(u⁻¹) : K) ^ 6 = 1 := by
      rw [← mul_pow, Units.mul_inv, one_pow]
    have huinv : (↑(u⁻¹) : K) ^ 6 = -1 := by
      rw [hu] at hcancel
      linear_combination -hcancel
    rw [huinv]
    ring

lemma weierstrass_sign_not_iso_ordered (K : Type) [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (D : K) (hD : D ≠ 0) :
    ¬ ∃ C : WeierstrassCurve.VariableChange K,
      C • ({ a₁ := 0, a₂ := 0, a₃ := 0, a₄ := 0, a₆ := 16 * D } : WeierstrassCurve K) =
        { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := 0, a₆ := -16 * D } := by
  rw [weierstrass_sign_iso_iff K D hD]
  rintro ⟨u, hu⟩
  have hnonneg : (0 : K) ≤ (u : K) ^ 6 := by
    have : (u : K) ^ 6 = ((u : K) ^ 3) ^ 2 := by ring
    rw [this]
    exact sq_nonneg _
  rw [hu] at hnonneg
  linarith

end MO472713Weierstrass

theorem OMA.solution : type_of% @OMA.S_mo_472713_c2.main :=
  ⟨MO472713Parent.parent_decomp,
   MO472713Weierstrass.mestre_points,
   fun _ _ _ a₂ a₁ a₀ _ =>
     ⟨fun x y hc hv hf => MO472713Weierstrass.forward_birational a₂ a₁ a₀ x y hc hv hf,
      fun X Y hw hd1 hd2 => MO472713Weierstrass.backward_birational a₂ a₁ a₀ X Y hw hd1 hd2⟩,
   MO472713Weierstrass.weierstrass_sign_iso_iff,
   MO472713Weierstrass.weierstrass_sign_not_iso_ordered⟩
