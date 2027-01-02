import OMAStatements.S_oeis_a368633_c2

/-!
# Proof of `oeis-a368633-c2`

- Part 1 (`sq_mod2`, `rel`, `b`, `exists_gf`, `step_mod2`, `parity_conj`): Existence of
  `A : PowerSeries ℤ` with `IsGF A` and Paul D. Hanna's parity characterization, preserved from
  `proofs/oeis-a368633.lean` (`@caa1982` PR 17125, shortened on main by `@romechenko` PR 50574,
  `@pankovpv` PR 304489, and `@Cameron-Lyons` site receipt 183964).
- Part 2 (`gf_unique`, `gf_quartic`): Uniqueness of `A` from the recursive coefficient relation
  and elimination of `B = rescale (-1) A` yielding `B = 2*A - 1 - 3*X*A^2` and the exact quartic
  `(1 - X) - (1 - 4*X)*A - 2*X*(1 + 3*X)*A^2 + 12*X^2*A^3 - 9*X^3*A^4 = 0` in `PowerSeries ℤ`.
- Part 3 (`deriv_step1`, `deriv_step2`, `deriv_step3`, `ode3_zero`, `gf_ode4`, `mathar_rec`):
  Differentiating the quartic three times in `PowerSeries ℤ` (clearing denominators by
  `Δ = X * (2304*X^4 - 5408*X^2 + 125)`) yields an exact order-3 inhomogeneous linear ODE `E = 0`,
  whose polynomial combination `N₁ * E' + N₀ * E` equals `W * (L(A) - R)` with
  `W = 32*X^3 - 144*X^2 - 198*X + 55` (constant term `55 ≠ 0`). Extracting `[X^n]` for `n ≥ 5`
  yields R. J. Mathar's exact order-5 D-finite recurrence.

Credit: `@pankajarm`; extending `oeis-a368633` by `@caa1982` (statement PR 13026, first proof
PR 17125), `@romechenko` (PR 50574), `@pankovpv` (PR 304489), and `@Cameron-Lyons` (site receipt
183964, current proof on main).
-/

namespace A368633C2

open OMA.S_oeis_a368633_c2 PowerSeries Finset

/-! ### Part 1: Parent existence and parity proof -/

private lemma sq_mod2 (A : ℤ⟦X⟧) (n : ℕ) :
    ((coeff n (A ^ 2) : ℤ) : ZMod 2) = if Even n then ((coeff (n / 2) A : ℤ) : ZMod 2) else 0 := by
  let B := map (Int.castRingHom (ZMod 2)) A
  have h : map (frobenius (ZMod 2) 2) (expand 2 (by decide) B) = B ^ 2 :=
    MvPowerSeries.map_frobenius_expand 2 (by decide)
  have p : ∀ x : ZMod 2, frobenius (ZMod 2) 2 x = x := by decide
  have e := congrArg (coeff n) h
  rw [coeff_map, p, coeff_expand] at e
  simpa only [even_iff_two_dvd, B, ← map_pow, coeff_map, Int.coe_castRingHom] using e.symm

private lemma rel (A : ℤ⟦X⟧) : IsGF A ↔ coeff 0 A = 1 ∧ ∀ n,
    coeff (n + 1) A = (2 - (-1) ^ n) * coeff n (A ^ 2) := by
  have e (P : ℕ → Prop) : (∀ n, P n) ↔ P 0 ∧ ∀ n, P (n + 1) :=
    ⟨fun h => ⟨h _, fun _ => h _⟩, fun h n => by cases n; exact h.1; apply h.2⟩
  rw [IsGF, PowerSeries.ext_iff, e, ← map_pow, mul_assoc]
  apply and_congr
  · simp
  apply forall_congr'
  intro n
  rw [map_sub, map_add, coeff_succ_X_mul, coeff_rescale,
    show (2 : ℤ⟦X⟧) = C (2 : ℤ) by simp, coeff_C_mul, coeff_succ_X_mul]
  simp [sub_mul]

private def b : ℕ → ℤ
  | 0 => 1
  | n + 1 => (2 - (-1) ^ n) * ∑ i : Fin (n + 1), b i * b (n - i)
decreasing_by all_goals (have := i.isLt; omega)

private lemma exists_gf : ∃ A : PowerSeries ℤ, IsGF A := by
  refine ⟨mk b, (rel _).mpr ⟨by rw [coeff_mk, b], ?_⟩⟩
  intro n
  simp only [pow_two, coeff_mul, coeff_mk]
  rw [b, Fin.sum_univ_eq_sum_range (fun i => b i * b (n - i)),
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

private lemma step_mod2 (A : ℤ⟦X⟧) (h : IsGF A) (n : ℕ) :
    ((coeff (n + 1) A : ℤ) : ZMod 2) = if Even n then ((coeff (n / 2) A : ℤ) : ZMod 2) else 0 := by
  rw [((rel A).mp h).2, Int.cast_mul, sq_mod2]
  rcases neg_one_pow_eq_or ℤ n with h | h <;> rw [h] <;> norm_num
  rw [show (3 : ZMod 2) = 1 by decide, one_mul]

private lemma parity_conj (A : PowerSeries ℤ) (h : IsGF A) (n : ℕ) :
    Odd (coeff n A) ↔ ∃ k : ℕ, n = 2 ^ k - 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => exact ⟨fun _ => ⟨0, rfl⟩, fun _ => by rw [((rel A).mp h).1]; decide⟩
    | succ n =>
      rw [← ZMod.intCast_eq_one_iff_odd, step_mod2 A h n]
      simp only [ite_eq_iff, zero_ne_one, and_false, or_false, ZMod.intCast_eq_one_iff_odd,
        ih (n / 2) (by omega), Nat.even_iff]
      constructor
      · rintro ⟨e, k, hk⟩
        exact ⟨k + 1, by rw [pow_succ]; have := Nat.one_le_two_pow (n := k); omega⟩
      rintro ⟨_ | k, hk⟩
      · simp at hk
      rw [pow_succ] at hk
      exact ⟨by omega, k, by omega⟩

/-! ### Part 2: Uniqueness and algebraic quartic -/

private lemma gf_unique (A B : PowerSeries ℤ) (hA : IsGF A) (hB : IsGF B) : A = B := by
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => rw [((rel A).mp hA).1, ((rel B).mp hB).1]
    | succ n =>
      rw [((rel A).mp hA).2, ((rel B).mp hB).2]
      congr 1
      simp only [pow_two, coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i A * coeff j A),
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i B * coeff j B)]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_range] at hk
      rw [ih k (by omega), ih (n - k) (by omega)]

private lemma gf_quartic (A : PowerSeries ℤ) (hA : IsGF A) :
    (1 - X) - (1 - 4 * X) * A - 2 * X * (1 + 3 * X) * A ^ 2 + 12 * X ^ 2 * A ^ 3
      - 9 * X ^ 3 * A ^ 4 = 0 := by
  set B : ℤ⟦X⟧ := rescale (-1 : ℤ) A
  have hB_inv : rescale (-1 : ℤ) B = A := by
    ext n
    simp only [B, coeff_rescale]
    rw [← mul_assoc, ← mul_pow]
    simp
  have h1 : A = 1 + 2 * X * A ^ 2 - X * B ^ 2 := hA
  have h2 : B = 1 - 2 * X * B ^ 2 + X * A ^ 2 := by
    have hr := congrArg (rescale (-1 : ℤ)) hA
    simp only [map_sub, map_add, map_mul, map_pow, map_one, map_ofNat, rescale_X, map_neg] at hr
    rw [hB_inv] at hr
    change B = _ at hr
    linear_combination hr
  have hB_eq : B = 2 * A - 1 - 3 * X * A ^ 2 := by
    linear_combination h2 - 2 * h1
  linear_combination -h1 + X * (B + (2 * A - 1 - 3 * X * A ^ 2)) * hB_eq

/-! ### Part 3: Order-3 ODE, Order-4 ODE, and Mathar's order-5 recurrence -/

private noncomputable abbrev D := d⁄dX ℤ

private lemma poly_ne_zero_of_const_ne_zero (f : ℤ⟦X⟧) (h : constantCoeff f ≠ 0) : f ≠ 0 := by
  intro hz
  apply h
  rw [hz, map_zero]

private noncomputable def Δ : ℤ⟦X⟧ := X * (2304 * X ^ 4 - 5408 * X ^ 2 + 125)

private noncomputable def f10 : ℤ⟦X⟧ := -672 * X ^ 3 - 576 * X ^ 2 + 130 * X + 125
private noncomputable def f11 : ℤ⟦X⟧ := -576 * X ^ 4 + 3168 * X ^ 3 + 4596 * X ^ 2 + 120 * X - 125
private noncomputable def f12 : ℤ⟦X⟧ := -2016 * X ^ 4 - 4560 * X ^ 3 - 1890 * X ^ 2
private noncomputable def f13 : ℤ⟦X⟧ := 1728 * X ^ 5 + 5472 * X ^ 4 + 1620 * X ^ 3

private noncomputable def F1 (A : ℤ⟦X⟧) : ℤ⟦X⟧ :=
  f10 + f11 * A + f12 * A ^ 2 + f13 * A ^ 3

private noncomputable def f20 : ℤ⟦X⟧ :=
  4091904 * X ^ 7 + 3677184 * X ^ 6 - 6592512 * X ^ 5 - 6668160 * X ^ 4
    + 811120 * X ^ 3 + 2083500 * X ^ 2 - 1250 * X - 31250
private noncomputable def f21 : ℤ⟦X⟧ :=
  663552 * X ^ 8 - 23279616 * X ^ 7 - 28800000 * X ^ 6 + 36403968 * X ^ 5
    + 47444640 * X ^ 4 + 1475880 * X ^ 3 - 2526000 * X ^ 2 - 30000 * X + 31250
private noncomputable def f22 : ℤ⟦X⟧ :=
  12275712 * X ^ 8 + 33758208 * X ^ 7 - 493056 * X ^ 6 - 54577536 * X ^ 5
    - 30501360 * X ^ 4 + 691500 * X ^ 3 + 472500 * X ^ 2
private noncomputable def f23 : ℤ⟦X⟧ :=
  -9953280 * X ^ 9 - 42301440 * X ^ 8 - 912384 * X ^ 7 + 69698304 * X ^ 6
    + 26174880 * X ^ 5 - 927000 * X ^ 4 - 405000 * X ^ 3

private noncomputable def F2 (A : ℤ⟦X⟧) : ℤ⟦X⟧ :=
  f20 + f21 * A + f22 * A ^ 2 + f23 * A ^ 3

private noncomputable def f30 : ℤ⟦X⟧ :=
  -32487505920 * X ^ 11 - 29620961280 * X ^ 10 + 95700123648 * X ^ 9 + 94432739328 * X ^ 8
    - 100773826560 * X ^ 7 - 121718780928 * X ^ 6 + 4349068800 * X ^ 5 + 42863352000 * X ^ 4
    + 157035000 * X ^ 3 - 1218000000 * X ^ 2 + 468750 * X + 11718750
private noncomputable def f31 : ℤ⟦X⟧ :=
  2293235712 * X ^ 12 + 211742097408 * X ^ 11 + 240407543808 * X ^ 10 - 638212276224 * X ^ 9
    - 778054754304 * X ^ 8 + 602096596992 * X ^ 7 + 776599676928 * X ^ 6 + 21072067200 * X ^ 5
    - 60018162000 * X ^ 4 - 912285000 * X ^ 3 + 1454250000 * X ^ 2 + 11250000 * X - 11718750
private noncomputable def f32 : ℤ⟦X⟧ :=
  -97462517760 * X ^ 12 - 308440203264 * X ^ 11 + 79562539008 * X ^ 10 + 940235931648 * X ^ 9
    + 363533709312 * X ^ 8 - 913451996160 * X ^ 7 - 613160755200 * X ^ 6 + 22951656000 * X ^ 5
    + 17893845000 * X ^ 4 - 259312500 * X ^ 3 - 177187500 * X ^ 2
private noncomputable def f33 : ℤ⟦X⟧ :=
  75676778496 * X ^ 13 + 399023013888 * X ^ 12 - 33634123776 * X ^ 11 - 1244550168576 * X ^ 10
    - 350516699136 * X ^ 9 + 1212092135424 * X ^ 8 + 528042240000 * X ^ 7 - 31747248000 * X ^ 6
    - 15374610000 * X ^ 5 + 347625000 * X ^ 4 + 151875000 * X ^ 3

private noncomputable def F3 (A : ℤ⟦X⟧) : ℤ⟦X⟧ :=
  f30 + f31 * A + f32 * A ^ 2 + f33 * A ^ 3

private lemma D_Δ : D Δ = 11520 * X ^ 4 - 16224 * X ^ 2 + 125 := by
  unfold Δ
  simp [D]
  simp only [← map_ofNat C, PowerSeries.derivative_C]
  simp only [map_ofNat]
  ring

private lemma deriv_step1 (A : ℤ⟦X⟧) (hA : IsGF A) : Δ * D A = F1 A := by
  have hP := gf_quartic A hA
  have hdP :
      (-1 + 4 * X - 4 * X * (1 + 3 * X) * A + 36 * X ^ 2 * A ^ 2 - 36 * X ^ 3 * A ^ 3) * D A
        + (-1 + 4 * A - (2 + 12 * X) * A ^ 2 + 24 * X * A ^ 3 - 27 * X ^ 2 * A ^ 4) = 0 := by
    have h0 := congrArg D hP
    simp [D] at h0
    simp only [← map_ofNat C, PowerSeries.derivative_C] at h0
    simp only [map_ofNat] at h0
    linear_combination h0
  have hPu_ne :
      (-1 + 4 * X - 4 * X * (1 + 3 * X) * A + 36 * X ^ 2 * A ^ 2 - 36 * X ^ 3 * A ^ 3 : ℤ⟦X⟧) ≠
        0 :=
    poly_ne_zero_of_const_ne_zero _ (by simp)
  apply mul_left_cancel₀ hPu_ne
  let q1 : ℤ⟦X⟧ :=
    (2304 * X ^ 4 + 4992 * X ^ 3 + 1216 * X ^ 2 + 120 * X - 125 : ℤ⟦X⟧)
    + (-5760 * X ^ 4 - 10944 * X ^ 3 - 5400 * X ^ 2 : ℤ⟦X⟧) * A
    + (6912 * X ^ 5 + 21888 * X ^ 4 + 6480 * X ^ 3 : ℤ⟦X⟧) * A ^ 2
  dsimp only [Δ, F1, f10, f11, f12, f13]
  linear_combination (X * (2304 * X ^ 4 - 5408 * X ^ 2 + 125)) * hdP - q1 * hP

private lemma deriv_step2 (A : ℤ⟦X⟧) (hA : IsGF A) : Δ ^ 2 * D (D A) = F2 A := by
  have hP := gf_quartic A hA
  have hF1 := deriv_step1 A hA
  have hd1 : D (Δ * D A) = D (F1 A) := congrArg D hF1
  have hmul : Δ ^ 2 * D (D A) = Δ * D (F1 A) - D Δ * F1 A := by
    simp only [D, Derivation.leibniz, smul_eq_mul] at hd1
    linear_combination Δ * hd1 - D Δ * hF1
  have hDF1 :
      D (F1 A) =
        ((-2016 * X ^ 2 - 1152 * X + 130 : ℤ⟦X⟧)
          + (-2304 * X ^ 3 + 9504 * X ^ 2 + 9192 * X + 120 : ℤ⟦X⟧) * A
          + (-8064 * X ^ 3 - 13680 * X ^ 2 - 3780 * X : ℤ⟦X⟧) * A ^ 2
          + (8640 * X ^ 4 + 21888 * X ^ 3 + 4860 * X ^ 2 : ℤ⟦X⟧) * A ^ 3)
        + (f11 + 2 * f12 * A + 3 * f13 * A ^ 2) * D A := by
    unfold F1 f10 f11 f12 f13
    simp [D]
    simp only [← map_ofNat C, PowerSeries.derivative_C]
    simp only [map_ofNat]
    ring
  rw [hmul, hDF1, mul_add, mul_left_comm Δ _ (D A), hF1, D_Δ]
  let q2 : ℤ⟦X⟧ :=
    (608256 * X ^ 6 + 2101248 * X ^ 5 + 1694976 * X ^ 4 + 1969920 * X ^ 3 + 534600 * X ^ 2 : ℤ⟦X⟧)
    + (-995328 * X ^ 7 - 6303744 * X ^ 6 - 11847168 * X ^ 5 - 5909760 * X ^ 4
        - 874800 * X ^ 3 : ℤ⟦X⟧) * A
  dsimp only [Δ, F1, F2, f10, f11, f12, f13, f20, f21, f22, f23]
  linear_combination q2 * hP

private lemma deriv_step3 (A : ℤ⟦X⟧) (hA : IsGF A) : Δ ^ 3 * D (D (D A)) = F3 A := by
  have hP := gf_quartic A hA
  have hF1 := deriv_step1 A hA
  have hF2 := deriv_step2 A hA
  have hd2 : D (Δ ^ 2 * D (D A)) = D (F2 A) := congrArg D hF2
  have hmul : Δ ^ 3 * D (D (D A)) = Δ * D (F2 A) - 2 * D Δ * F2 A := by
    simp only [D, Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul] at hd2
    linear_combination Δ * hd2 - 2 * D Δ * hF2
  have hDF2 :
      D (F2 A) =
        ((28643328 * X ^ 6 + 22063104 * X ^ 5 - 32962560 * X ^ 4 - 26672640 * X ^ 3
            + 2433360 * X ^ 2 + 4167000 * X - 1250 : ℤ⟦X⟧)
          + (5308416 * X ^ 7 - 162957312 * X ^ 6 - 172800000 * X ^ 5 + 182019840 * X ^ 4
            + 189778560 * X ^ 3 + 4427640 * X ^ 2 - 5052000 * X - 30000 : ℤ⟦X⟧) * A
          + (98205696 * X ^ 7 + 236307456 * X ^ 6 - 2958336 * X ^ 5 - 272887680 * X ^ 4
            - 122005440 * X ^ 3 + 2074500 * X ^ 2 + 945000 * X : ℤ⟦X⟧) * A ^ 2
          + (-89579520 * X ^ 8 - 338411520 * X ^ 7 - 6386688 * X ^ 6 + 418189824 * X ^ 5
            + 130874400 * X ^ 4 - 3708000 * X ^ 3 - 1215000 * X ^ 2 : ℤ⟦X⟧) * A ^ 3)
        + (f21 + 2 * f22 * A + 3 * f23 * A ^ 2) * D A := by
    unfold F2 f20 f21 f22 f23
    simp [D]
    simp only [← map_ofNat C, PowerSeries.derivative_C]
    simp only [map_ofNat]
    ring
  rw [hmul, hDF2, mul_add, mul_left_comm Δ _ (D A), hF1, D_Δ]
  let q3 : ℤ⟦X⟧ :=
    (-3758358528 * X ^ 10 - 14752088064 * X ^ 9 - 5717606400 * X ^ 8 + 7352561664 * X ^ 7
      + 12260779008 * X ^ 6 + 26416684800 * X ^ 5 + 8486750400 * X ^ 4 - 370710000 * X ^ 3
      - 133650000 * X ^ 2 : ℤ⟦X⟧)
    + (5733089280 * X ^ 11 + 42520412160 * X ^ 10 + 83058130944 * X ^ 9 - 15639257088 * X ^ 8
      - 141713750016 * X ^ 7 - 84846113280 * X ^ 6 - 12210307200 * X ^ 5 + 1239300000 * X ^ 4
      + 218700000 * X ^ 3 : ℤ⟦X⟧) * A
  dsimp only [Δ, F1, F2, F3, f10, f11, f12, f13, f20, f21, f22, f23, f30, f31, f32, f33]
  linear_combination q3 * hP

private noncomputable def Wpoly : ℤ⟦X⟧ := 32 * X ^ 3 - 144 * X ^ 2 - 198 * X + 55
private noncomputable def Bpoly : ℤ⟦X⟧ := -13824 * X ^ 3 - 82944 * X ^ 2 + 27168 * X + 31680
private noncomputable def A0poly : ℤ⟦X⟧ :=
  55296 * X ^ 5 - 456192 * X ^ 4 - 1036800 * X ^ 3 + 268704 * X ^ 2 + 197832 * X - 328680
private noncomputable def A1poly : ℤ⟦X⟧ :=
  497664 * X ^ 6 - 3151872 * X ^ 5 - 5847552 * X ^ 4 + 3428352 * X ^ 3
    + 4552008 * X ^ 2 - 2041320 * X + 49500
private noncomputable def A2poly : ℤ⟦X⟧ :=
  442368 * X ^ 7 - 2322432 * X ^ 6 - 4168704 * X ^ 5 + 4255488 * X ^ 4
    + 5353920 * X ^ 3 - 1802640 * X ^ 2 - 49500 * X + 20625

private lemma ode3_zero (A : ℤ⟦X⟧) (hA : IsGF A) :
    Bpoly + A0poly * A + A1poly * D A + A2poly * D (D A) + (Δ * Wpoly) * D (D (D A)) = 0 := by
  have hF1 := deriv_step1 A hA
  have hF2 := deriv_step2 A hA
  have hF3 := deriv_step3 A hA
  have hΔ_ne : Δ ≠ 0 :=
    mul_ne_zero X_ne_zero (poly_ne_zero_of_const_ne_zero _ (by simp [map_ofNat]))
  apply mul_left_cancel₀ (pow_ne_zero 2 hΔ_ne)
  rw [mul_zero]
  have hsub :
      Δ ^ 2 * (Bpoly + A0poly * A + A1poly * D A + A2poly * D (D A) + (Δ * Wpoly) * D (D (D A))) =
        Δ ^ 2 * Bpoly + Δ ^ 2 * A0poly * A + Δ * A1poly * F1 A + A2poly * F2 A + Wpoly * F3 A := by
    linear_combination Δ * A1poly * hF1 + A2poly * hF2 + Wpoly * hF3
  rw [hsub]
  unfold Δ Wpoly Bpoly A0poly A1poly A2poly F1 F2 F3 f10 f11 f12 f13 f20 f21 f22 f23 f30 f31 f32 f33
  ring

private lemma gf_ode4 (A : ℤ⟦X⟧) (hA : IsGF A) :
    (-3173440896 * X ^ 5 + 4490886240 * X ^ 4 - 1903783176 * X ^ 3 + 2270168856 * X ^ 2 : ℤ⟦X⟧) * A
    + (-40737700224 * X ^ 6 + 37924308864 * X ^ 5 - 7452669384 * X ^ 4
        - 2035407096 * X ^ 3 - 341892900 * X ^ 2 : ℤ⟦X⟧) * D A
    + (-55829357568 * X ^ 7 + 40155958656 * X ^ 6 + 27348858048 * X ^ 5
        - 26904592872 * X ^ 4 + 461632800 * X ^ 3 - 142455375 * X ^ 2 : ℤ⟦X⟧) * D (D A)
    + (-18843333120 * X ^ 8 + 11417580288 * X ^ 7 + 25175159360 * X ^ 6
        - 16494600096 * X ^ 5 - 141476250 * X ^ 4 + 143065875 * X ^ 3 : ℤ⟦X⟧) * D (D (D A))
    + (-1623564288 * X ^ 9 + 878059008 * X ^ 8 + 3810866176 * X ^ 7
        - 2060999616 * X ^ 6 - 88084000 * X ^ 5 + 47637750 * X ^ 4 : ℤ⟦X⟧) * D (D (D (D A))) =
      -184523616 * X ^ 3 + 218811456 * X ^ 2 := by
  have hE := ode3_zero A hA
  have hdE : D (Bpoly + A0poly * A + A1poly * D A + A2poly * D (D A)
      + (Δ * Wpoly) * D (D (D A))) = 0 := by
    rw [hE, map_zero]
  have hdE_exp :
      (-41472 * X ^ 2 - 165888 * X + 27168 : ℤ⟦X⟧)
      + (276480 * X ^ 4 - 1824768 * X ^ 3 - 3110400 * X ^ 2 + 537408 * X + 197832 : ℤ⟦X⟧) * A
      + (3041280 * X ^ 5 - 16215552 * X ^ 4 - 24427008 * X ^ 3 + 10553760 * X ^ 2
          + 9301848 * X - 2370000 : ℤ⟦X⟧) * D A
      + (3594240 * X ^ 6 - 17086464 * X ^ 5 - 26691072 * X ^ 4 + 20450304 * X ^ 3
          + 20613768 * X ^ 2 - 5646600 * X : ℤ⟦X⟧) * D (D A)
      + (1032192 * X ^ 7 - 4644864 * X ^ 6 - 7944192 * X ^ 5 + 8782848 * X ^ 4
          + 9653056 * X ^ 3 - 2748960 * X ^ 2 - 99000 * X + 27500 : ℤ⟦X⟧) * D (D (D A))
      + (73728 * X ^ 8 - 331776 * X ^ 7 - 629248 * X ^ 6 + 905472 * X ^ 5
          + 1074784 * X ^ 4 - 315440 * X ^ 3 - 24750 * X ^ 2 + 6875 * X : ℤ⟦X⟧) *
          D (D (D (D A))) = 0 := by
    have h0 := hdE
    unfold Δ Wpoly Bpoly A0poly A1poly A2poly at h0
    simp [D] at h0
    simp only [← map_ofNat C, PowerSeries.derivative_C] at h0
    simp only [map_ofNat] at h0
    linear_combination h0
  have hW_ne : Wpoly ≠ 0 := poly_ne_zero_of_const_ne_zero _ (by simp [Wpoly, map_ofNat])
  apply mul_left_cancel₀ hW_ne
  let N1 : ℤ⟦X⟧ := -38 * X ^ 3 * (18544 * X - 10029)
  let N0 : ℤ⟦X⟧ := X ^ 2 * (1686878 * X - 379881)
  unfold Δ Bpoly A0poly A1poly A2poly at hE
  unfold Wpoly at hE ⊢
  linear_combination N1 * hdE_exp + N0 * hE

private lemma mathar_rec (A : PowerSeries ℤ) (hA : IsGF A) (n : ℕ) (hn : 5 ≤ n) :
    375 * (n : ℤ) * (127034 * (n : ℤ) - 380695) * ((n : ℤ) - 1) * ((n : ℤ) + 1) * coeff n A
    - 50 * (n : ℤ) * ((n : ℤ) - 1) *
        (1761680 * (n : ℤ) ^ 2 - 13025595 * (n : ℤ) + 22423399) * coeff (n - 1) A
    - 24 * ((n : ℤ) - 1) *
        (85874984 * (n : ℤ) ^ 3 - 429099788 * (n : ℤ) ^ 2 + 603573743 * (n : ℤ) - 272338575) *
        coeff (n - 2) A
    + 8 * (476358272 * (n : ℤ) ^ 4 - 5427553976 * (n : ℤ) ^ 3 + 22342502584 * (n : ℤ) ^ 2
        - 39872302249 * (n : ℤ) + 26255347914) * coeff (n - 3) A
    + 864 * (2 * (n : ℤ) - 7) *
        (508136 * (n : ℤ) ^ 3 - 2793120 * (n : ℤ) ^ 2 + 5307886 * (n : ℤ) - 3864543) *
        coeff (n - 4) A
    - 1152 * ((n : ℤ) - 4) * (352336 * (n : ℤ) - 843439) * (2 * (n : ℤ) - 7) *
        (2 * (n : ℤ) - 9) * coeff (n - 5) A = 0 := by
  obtain ⟨k, rfl⟩ := le_iff_exists_add'.1 hn
  have hode := gf_ode4 A hA
  have hrew :
      C (-3173440896 : ℤ) * (X ^ 5 * A) + C (4490886240 : ℤ) * (X ^ 4 * A)
      + C (-1903783176 : ℤ) * (X ^ 3 * A) + C (2270168856 : ℤ) * (X ^ 2 * A)
      + C (-40737700224 : ℤ) * (X ^ 6 * D A) + C (37924308864 : ℤ) * (X ^ 5 * D A)
      + C (-7452669384 : ℤ) * (X ^ 4 * D A) + C (-2035407096 : ℤ) * (X ^ 3 * D A)
      + C (-341892900 : ℤ) * (X ^ 2 * D A)
      + C (-55829357568 : ℤ) * (X ^ 7 * D (D A)) + C (40155958656 : ℤ) * (X ^ 6 * D (D A))
      + C (27348858048 : ℤ) * (X ^ 5 * D (D A)) + C (-26904592872 : ℤ) * (X ^ 4 * D (D A))
      + C (461632800 : ℤ) * (X ^ 3 * D (D A)) + C (-142455375 : ℤ) * (X ^ 2 * D (D A))
      + C (-18843333120 : ℤ) * (X ^ 8 * D (D (D A))) + C (11417580288 : ℤ) * (X ^ 7 * D (D (D A)))
      + C (25175159360 : ℤ) * (X ^ 6 * D (D (D A))) + C (-16494600096 : ℤ) * (X ^ 5 * D (D (D A)))
      + C (-141476250 : ℤ) * (X ^ 4 * D (D (D A))) + C (143065875 : ℤ) * (X ^ 3 * D (D (D A)))
      + C (-1623564288 : ℤ) * (X ^ 9 * D (D (D (D A))))
      + C (878059008 : ℤ) * (X ^ 8 * D (D (D (D A))))
      + C (3810866176 : ℤ) * (X ^ 7 * D (D (D (D A))))
      + C (-2060999616 : ℤ) * (X ^ 6 * D (D (D (D A))))
      + C (-88084000 : ℤ) * (X ^ 5 * D (D (D (D A))))
      + C (47637750 : ℤ) * (X ^ 4 * D (D (D (D A)))) =
      C (-184523616 : ℤ) * X ^ 3 + C (218811456 : ℤ) * X ^ 2 := by
    simp only [map_neg, map_ofNat]
    linear_combination hode
  have hc := congrArg (coeff (k + 5)) hrew
  simp only [map_add, PowerSeries.coeff_C_mul] at hc
  have hrhs : coeff (k + 5) (X ^ 3 : ℤ⟦X⟧) = 0 ∧ coeff (k + 5) (X ^ 2 : ℤ⟦X⟧) = 0 := by
    constructor <;> rw [PowerSeries.coeff_X_pow] <;> simp [show k + 5 ≠ 3 by omega,
      show k + 5 ≠ 2 by omega]
  rw [hrhs.1, hrhs.2, mul_zero, mul_zero, add_zero] at hc
  rcases k with _ | _ | _ | _ | k <;>
  · simp (disch := omega) only [D, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_derivative,
      Nat.reduceAdd, Nat.reduceSub] at hc ⊢
    try simp only [show k + 1 + 1 + 1 + 1 + 5 = k + 9 by omega,
      show k + 9 - 1 = k + 8 by omega, show k + 9 - 2 = k + 7 by omega,
      show k + 9 - 3 = k + 6 by omega, show k + 9 - 4 = k + 5 by omega,
      show k + 9 - 5 = k + 4 by omega, show k + 9 - 6 = k + 3 by omega,
      show k + 9 - 7 = k + 2 by omega, show k + 9 - 8 = k + 1 by omega,
      show k + 9 - 9 = k by omega] at hc ⊢
    try simp only [PowerSeries.coeff_derivative] at hc
    push_cast at hc ⊢
    linear_combination hc

end A368633C2

theorem OMA.solution : type_of% @OMA.S_oeis_a368633_c2.main :=
  ⟨A368633C2.exists_gf, A368633C2.parity_conj, A368633C2.mathar_rec,
   A368633C2.gf_unique, A368633C2.gf_quartic⟩
