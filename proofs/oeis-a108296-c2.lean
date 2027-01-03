import OMAStatements.S_oeis_a108296_c2

/-!
# Proof of `oeis-a108296-c2`

- Part 1 (`parent_main`): Proves Mathar's recurrence for the generating-function proxy `a`,
  adapted from the parent proof of `oeis-a108296` by `@pattie7703` (PR 19516) and
  `@mikkolaaks0` (latest shortening on main).
- Part 2 (`aName_eq_a`): Proves `(aName n : ℚ) = a n` via formal power series in `ℚ⟦X⟧`:
  swapping the summation order expresses `G = PowerSeries.mk (fun n => (aName n : ℚ))` as
  `((1 - X) * (1 - X^2))⁻¹ * subst u catPS` with `u = X^3 * ((1 - X) * (1 - X^2))⁻¹`, so
  the Catalan functional equation `t * catPS^2 - catPS + 1 = 0` yields
  `((1 - X^2) - 2 * X^3 * (1 - X^2) * G)^2 = R = S^2`, forcing `X^3 * G = (1 - X^2 - S) * (2 - 2 * X^2)⁻¹`.
- Part 3 (`aName_rec`, `aName_initial`): Deduces Mathar's recurrence directly over `ℤ` for
  `aName` and verifies the initial values `1, 1, 2, 3, 5, 8, 14`.

Credit: `@pankajarm`; extending `oeis-a108296` by `@vivanpoddar` (statement PR 17440),
`@pattie7703` (first proof PR 19516), and `@mikkolaaks0` (latest shortening on main).
-/

namespace A108296C2

open PowerSeries OMA.S_oeis_a108296_c2 Finset

private noncomputable abbrev D := d⁄dX ℚ

private lemma ode (S0 V T : ℚ⟦X⟧) (q : T = V * S0) :
    2 * S0 ^ 2 * V * D T = (2 * S0 ^ 2 * D V + V * D (S0 ^ 2)) * T := by
  rw [q]; simp; ring

private lemma S_sq : S ^ 2 = R := by
  have u : HasSubst (R - 1) := .of_constantCoeff_zero' (by simp [R])
  rw [S, ← coe_substAlgHom u, ← map_pow, sq, ← binomialSeries_add,
    show (1 / 2 : ℚ) + 1 / 2 = (1 : ℕ) by norm_num,
    binomialSeries_nat, pow_one, map_add, map_one, substAlgHom_X]
  ring

private lemma parent_main :
    ∀ n : ℕ, 5 ≤ n →
      ((n : ℚ) + 3) * a n + (-(n : ℚ) - 2) * a (n - 1) + (-2 * (n : ℚ) - 2) * a (n - 2)
        + (-2 * (n : ℚ) + 6) * a (n - 3) + ((n : ℚ) + 1) * a (n - 4)
        + (3 * (n : ℚ) - 6) * a (n - 5) = 0 := by
  have s : S ^ 2 = R := S_sq
  intro n hn
  obtain ⟨k, rfl⟩ := le_iff_exists_add'.1 hn
  unfold a
  generalize e : (_ * _⁻¹ : ℚ⟦X⟧) = A
  have q :
      -C 4 * D A + C 4 * D A * X + C 8 * D A * X ^ 2 + C 8 * D A * X ^ 3 - C 4 * D A * X ^ 4
        - C 12 * D A * X ^ 5 - C 24 * A * X ^ 2 - C 8 * A * X ^ 3 =
      -C 12 * X ^ 2 - C 4 * X ^ 3 := by
    refine mul_left_cancel₀ (a := (1 + X : ℚ⟦X⟧))
      (ne_of_apply_ne constantCoeff (by simp)) ?_
    have h := ode S (-1)
      (A * (2 - 2 * X ^ 2) - (1 - X ^ 2))
      (by rw [← e, mul_assoc, PowerSeries.inv_mul_cancel]; ring; simp [map_ofNat])
    simp [s, R, ← map_ofNat C] at h
    simp only [map_ofNat] at h ⊢
    linear_combination h
  have c := congrArg (coeff (k + 7)) q
  simp [coeff_mul_X_pow', coeff_derivative] at c ⊢
  linear_combination -1 / 4 * c

/-! ### Part 2: Power-series bridge from A086617 diagonal sums to `a` -/

private noncomputable def catPS : ℚ⟦X⟧ :=
  PowerSeries.mk fun n => (catalan n : ℚ)

private lemma catPS_eq : X * catPS ^ 2 - catPS + 1 = 0 := by
  ext n
  cases n with
  | zero =>
    simp [catPS]
  | succ n =>
    rw [map_add, map_sub, PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero n), add_zero,
      ← pow_one (X : ℚ⟦X⟧), coeff_X_pow_mul', if_pos (Nat.succ_le_succ (Nat.zero_le n)),
      Nat.add_sub_cancel, sq, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i catPS * coeff j catPS)]
    simp only [catPS, coeff_mk, map_zero]
    have hcat : (catalan (n + 1) : ℚ) =
        ∑ i ∈ range (n + 1), (catalan i : ℚ) * (catalan (n - i) : ℚ) := by
      rw [catalan_succ', Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => catalan i * catalan j)]
      push_cast
      rfl
    rw [hcat, sub_self]

private noncomputable def binPS (j : ℕ) : ℚ⟦X⟧ :=
  PowerSeries.mk fun r => (r.choose j : ℚ)

private lemma one_sub_X_pow_mul_binPS (j : ℕ) :
    (1 - X) ^ (j + 1) * binPS j = X ^ j := by
  induction j with
  | zero =>
    ext r
    rw [pow_one, pow_zero, sub_mul, one_mul, map_sub]
    cases r with
    | zero => simp [binPS]
    | succ r =>
      rw [← pow_one (X : ℚ⟦X⟧), coeff_X_pow_mul', if_pos (Nat.succ_le_succ (Nat.zero_le r)),
        Nat.add_sub_cancel, PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero r)]
      simp [binPS]
  | succ j ih =>
    have hstep : (1 - X) * binPS (j + 1) = X * binPS j := by
      ext r
      rw [sub_mul, one_mul, map_sub]
      cases r with
      | zero => simp [binPS]
      | succ r =>
        rw [← pow_one (X : ℚ⟦X⟧), coeff_X_pow_mul', if_pos (Nat.succ_le_succ (Nat.zero_le r)),
          Nat.add_sub_cancel, coeff_X_pow_mul', if_pos (Nat.succ_le_succ (Nat.zero_le r)),
          Nat.add_sub_cancel]
        simp only [binPS, coeff_mk, Nat.choose_succ_succ, Nat.cast_add]
        ring
    calc (1 - X) ^ (j + 2) * binPS (j + 1)
        = (1 - X) ^ (j + 1) * ((1 - X) * binPS (j + 1)) := by ring
      _ = (1 - X) ^ (j + 1) * (X * binPS j) := by rw [hstep]
      _ = X * ((1 - X) ^ (j + 1) * binPS j) := by ring
      _ = X * X ^ j := by rw [ih]
      _ = X ^ (j + 1) := by ring

private noncomputable def bin2PS (j : ℕ) : ℚ⟦X⟧ :=
  PowerSeries.mk fun r => if Even r then ((r / 2).choose j : ℚ) else 0

private lemma one_sub_X_sq_pow_mul_bin2PS (j : ℕ) :
    (1 - X ^ 2) ^ (j + 1) * bin2PS j = X ^ (2 * j) := by
  induction j with
  | zero =>
    ext r
    rw [pow_one, mul_zero, pow_zero, sub_mul, one_mul, map_sub, coeff_X_pow_mul']
    match r with
    | 0 => simp [bin2PS]
    | 1 =>
      rw [if_neg (by omega), PowerSeries.coeff_one, if_neg (by omega)]
      simp [bin2PS]
    | r + 2 =>
      rw [if_pos (by omega), Nat.add_sub_cancel, PowerSeries.coeff_one, if_neg (by omega)]
      simp only [bin2PS, coeff_mk, Nat.choose_zero_right, Nat.cast_one]
      have hev : Even (r + 2) ↔ Even r := by
        constructor
        · rintro ⟨m, hm⟩; exact ⟨m - 1, by omega⟩
        · rintro ⟨m, hm⟩; exact ⟨m + 1, by omega⟩
      by_cases h : Even r
      · rw [if_pos (hev.mpr h), if_pos h, sub_self]
      · rw [if_neg (mt hev.mp h), if_neg h, sub_self]
  | succ j ih =>
    have hstep : (1 - X ^ 2) * bin2PS (j + 1) = X ^ 2 * bin2PS j := by
      ext r
      rw [sub_mul, one_mul, map_sub, coeff_X_pow_mul', coeff_X_pow_mul']
      match r with
      | 0 => simp [bin2PS]
      | 1 => simp [bin2PS]
      | r + 2 =>
        rw [if_pos (by omega), if_pos (by omega), Nat.add_sub_cancel]
        simp only [bin2PS, coeff_mk]
        have hev : Even (r + 2) ↔ Even r := by
          constructor
          · rintro ⟨m, hm⟩; exact ⟨m - 1, by omega⟩
          · rintro ⟨m, hm⟩; exact ⟨m + 1, by omega⟩
        by_cases h : Even r
        · rw [if_pos (hev.mpr h), if_pos h, if_pos h]
          have hdiv : (r + 2) / 2 = r / 2 + 1 := by omega
          rw [hdiv, Nat.choose_succ_succ, Nat.cast_add, Nat.succ_eq_add_one]
          ring
        · rw [if_neg (mt hev.mp h), if_neg h, if_neg h, sub_self]
    calc (1 - X ^ 2) ^ (j + 2) * bin2PS (j + 1)
        = (1 - X ^ 2) ^ (j + 1) * ((1 - X ^ 2) * bin2PS (j + 1)) := by ring
      _ = (1 - X ^ 2) ^ (j + 1) * (X ^ 2 * bin2PS j) := by rw [hstep]
      _ = X ^ 2 * ((1 - X ^ 2) ^ (j + 1) * bin2PS j) := by ring
      _ = X ^ 2 * X ^ (2 * j) := by rw [ih]
      _ = X ^ (2 * (j + 1)) := by ring

private lemma aName_eq_a (n : ℕ) : (aName n : ℚ) = a n := by
  set D0 : ℚ⟦X⟧ := (1 - X) * (1 - X ^ 2)
  have hD0_unit : constantCoeff D0 ≠ 0 := by
    simp [D0]
  have hD0_mul_inv : D0 * D0⁻¹ = 1 := PowerSeries.mul_inv_cancel D0 hD0_unit
  set u : ℚ⟦X⟧ := X ^ 3 * D0⁻¹
  have hu_const : constantCoeff u = 0 := by
    simp [u]
  have hu_subst : HasSubst u := .of_constantCoeff_zero hu_const
  -- Key identity: `binPS j * bin2PS j = D0⁻¹ * u ^ j`
  have hbin_prod : ∀ j : ℕ, binPS j * bin2PS j = D0⁻¹ * u ^ j := by
    intro j
    have hmul : D0 ^ (j + 1) * (binPS j * bin2PS j) = X ^ (3 * j) := by
      calc D0 ^ (j + 1) * (binPS j * bin2PS j)
          = ((1 - X) ^ (j + 1) * binPS j) * ((1 - X ^ 2) ^ (j + 1) * bin2PS j) := by
            dsimp only [D0]; rw [mul_pow]; ring
        _ = X ^ j * X ^ (2 * j) := by
            rw [one_sub_X_pow_mul_binPS, one_sub_X_sq_pow_mul_bin2PS]
        _ = X ^ (3 * j) := by ring
    have hinv_pow : (D0⁻¹) ^ (j + 1) * D0 ^ (j + 1) = 1 := by
      rw [← mul_pow, mul_comm, hD0_mul_inv, one_pow]
    calc binPS j * bin2PS j
        = ((D0⁻¹) ^ (j + 1) * D0 ^ (j + 1)) * (binPS j * bin2PS j) := by rw [hinv_pow, one_mul]
      _ = (D0⁻¹) ^ (j + 1) * (D0 ^ (j + 1) * (binPS j * bin2PS j)) := by ring
      _ = (D0⁻¹) ^ (j + 1) * X ^ (3 * j) := by rw [hmul]
      _ = D0⁻¹ * (X ^ 3 * D0⁻¹) ^ j := by rw [mul_pow, ← pow_mul]; ring
  -- Define `G := D0⁻¹ * subst u catPS` and show `coeff n G = aName n`
  set G : ℚ⟦X⟧ := D0⁻¹ * PowerSeries.subst u catPS
  have hG_coeff : ∀ m : ℕ, coeff m G = (aName m : ℚ) := by
    intro m
    -- Rewrite `D0⁻¹ * subst u catPS` coefficient-wise
    have hG_sum : coeff m G = ∑ j ∈ range (m + 1), (catalan j : ℚ) * coeff m (binPS j * bin2PS j) := by
      have hterm : ∀ j : ℕ, coeff m (D0⁻¹ * u ^ j) = coeff m (binPS j * bin2PS j) := fun j => by
        rw [hbin_prod j]
      dsimp only [G]
      rw [PowerSeries.coeff_mul]
      have hsubst : ∀ d ≤ m, coeff d (PowerSeries.subst u catPS) =
          ∑ j ∈ range (m + 1), (catalan j : ℚ) * coeff d (u ^ j) := by
        intro d hd
        rw [PowerSeries.coeff_subst' hu_subst]
        rw [finsum_eq_sum_of_support_subset (s := range (m + 1))]
        · refine sum_congr rfl fun j _ => by simp [catPS]
        · intro j hj
          simp only [Function.mem_support, ne_eq] at hj
          rw [mem_coe, mem_range]
          by_contra hge
          apply hj
          have hpow : u ^ j = X ^ (3 * j) * (D0⁻¹) ^ j := by
            dsimp only [u]; rw [mul_pow, ← pow_mul]
          rw [hpow, coeff_X_pow_mul', if_neg (by omega), smul_zero]
      have h1 : ∑ p ∈ HasAntidiagonal.antidiagonal m,
          coeff p.1 D0⁻¹ * coeff p.2 (PowerSeries.subst u catPS) =
          ∑ p ∈ HasAntidiagonal.antidiagonal m,
            ∑ j ∈ range (m + 1), (catalan j : ℚ) * (coeff p.1 D0⁻¹ * coeff p.2 (u ^ j)) := by
        refine sum_congr rfl fun p hp => ?_
        have hsum : p.1 + p.2 = m := HasAntidiagonal.mem_antidiagonal.mp hp
        rw [hsubst p.2 (by omega), Finset.mul_sum]
        refine sum_congr rfl fun j _ => by ring
      rw [h1, Finset.sum_comm]
      refine sum_congr rfl fun j _ => ?_
      rw [← Finset.mul_sum, ← PowerSeries.coeff_mul, hterm j]
    rw [hG_sum]
    -- Expand `coeff m (binPS j * bin2PS j)` and swap sum with `aName m`
    have hcoeff_prod : ∀ j : ℕ, coeff m (binPS j * bin2PS j) =
        ∑ k ∈ range (m / 2 + 1), (((m - 2 * k).choose j : ℚ) * (k.choose j : ℚ)) := by
      intro j
      rw [PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i r => coeff i (binPS j) * coeff r (bin2PS j))]
      trans (∑ r ∈ range (m + 1), coeff (m - r) (binPS j) * coeff r (bin2PS j))
      · rw [← Finset.sum_range_reflect]
        refine sum_congr rfl fun r hr => ?_
        have hrm : r ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hr)
        have h1 : m.succ - 1 - r = m - r := by omega
        rw [h1, Nat.sub_sub_self hrm]
      · simp only [binPS, bin2PS, coeff_mk, mul_ite, mul_zero]
        rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun r _ => r / 2) ?_ ?_ ?_ ?_
        · intro r hr
          simp only [mem_filter, mem_range] at hr
          rw [mem_range]; omega
        · intro r₁ hr₁ r₂ hr₂ h
          simp only [mem_filter, mem_range] at hr₁ hr₂
          rcases hr₁.2 with ⟨k₁, hk₁⟩
          rcases hr₂.2 with ⟨k₂, hk₂⟩
          omega
        · intro k hk
          rw [mem_range] at hk
          exact ⟨2 * k, mem_filter.mpr ⟨mem_range.mpr (by omega), ⟨k, by omega⟩⟩, by omega⟩
        · intro r hr
          simp only [mem_filter, mem_range] at hr
          rcases hr.2 with ⟨k, hk⟩
          have hdiv : r / 2 = k := by omega
          have h2k : 2 * k = r := by omega
          rw [hdiv, h2k]
    simp_rw [hcoeff_prod, Finset.mul_sum]
    rw [Finset.sum_comm]
    unfold aName
    rw [Nat.cast_sum]
    refine sum_congr rfl fun k hk => ?_
    have hk_le : k ≤ m / 2 := Nat.lt_succ_iff.mp (mem_range.mp hk)
    unfold triA086617
    rw [if_pos (by omega), Nat.cast_sum]
    have hsub_eq : m - k - k = m - 2 * k := by omega
    rw [hsub_eq]
    trans (∑ j ∈ range (m - 2 * k + 1), (catalan j : ℚ) * (((m - 2 * k).choose j : ℚ) * (k.choose j : ℚ)))
    · refine (Finset.sum_subset (Finset.range_mono (show m - 2 * k + 1 ≤ m + 1 by omega)) ?_).symm
      intro j hj hnot
      rw [mem_range] at hj hnot
      rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul, mul_zero]
    · refine sum_congr rfl fun j _ => by push_cast; ring
  -- Algebraic equation for `G`: `((1 - X^2) - 2 * X^3 * (1 - X^2) * G)^2 = R = S^2`
  have hcat_u : u * (PowerSeries.subst u catPS) ^ 2 - PowerSeries.subst u catPS + 1 = 0 := by
    have h := congrArg (PowerSeries.substAlgHom (R := ℚ) hu_subst) catPS_eq
    simp only [map_add, map_sub, map_mul, map_pow, map_one, map_zero,
      PowerSeries.substAlgHom_X, PowerSeries.coe_substAlgHom hu_subst] at h
    exact h
  have hG_quad : X ^ 3 * D0 * G ^ 2 - D0 * G + 1 = 0 := by
    have hH : PowerSeries.subst u catPS = D0 * G := by
      dsimp only [G]; rw [← mul_assoc, hD0_mul_inv, one_mul]
    have h1 : D0 * (u * (D0 * G) ^ 2 - D0 * G + 1) = D0 * 0 := by
      rw [← hH, hcat_u]
    have hDu : D0 * u = X ^ 3 := by
      dsimp only [u]; rw [mul_left_comm, hD0_mul_inv, mul_one]
    rw [mul_zero] at h1
    have h3 : D0 * (u * (D0 * G) ^ 2 - D0 * G + 1) =
        D0 * (X ^ 3 * D0 * G ^ 2 - D0 * G + 1) := by
      calc D0 * (u * (D0 * G) ^ 2 - D0 * G + 1)
          = (D0 * u) * D0 ^ 2 * G ^ 2 - D0 ^ 2 * G + D0 := by ring
        _ = X ^ 3 * D0 ^ 2 * G ^ 2 - D0 ^ 2 * G + D0 := by rw [hDu]
        _ = D0 * (X ^ 3 * D0 * G ^ 2 - D0 * G + 1) := by ring
    rw [h3] at h1
    exact mul_left_cancel₀ (ne_of_apply_ne constantCoeff hD0_unit) (by rw [h1, mul_zero])
  set Q : ℚ⟦X⟧ := (1 - X ^ 2) - 2 * X ^ 3 * (1 - X ^ 2) * G
  have hQ_sq : Q ^ 2 = S ^ 2 := by
    rw [S_sq]
    dsimp only [Q, R]
    have hD0_def : D0 = (1 - X) * (1 - X ^ 2) := rfl
    have hlin : (1 - X ^ 2 - 2 * X ^ 3 * (1 - X ^ 2) * G) ^ 2 -
        (1 - 2 * X ^ 2 - 4 * X ^ 3 - 3 * X ^ 4) =
        4 * X ^ 3 * (1 + X) * (X ^ 3 * D0 * G ^ 2 - D0 * G + 1) := by
      rw [hD0_def]; ring
    rw [hG_quad, mul_zero] at hlin
    exact sub_eq_zero.mp hlin
  have hQ_eq_S : Q = S := by
    have hfac : (Q - S) * (Q + S) = 0 := by
      linear_combination hQ_sq
    have hne : Q + S ≠ 0 := by
      apply ne_of_apply_ne constantCoeff
      have hSc : constantCoeff S = 1 := by
        have uR : HasSubst (R - 1) := .of_constantCoeff_zero' (by simp [R])
        rw [S, ← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_subst' uR,
          finsum_eq_single _ 0]
        · simp
        · intro d hd
          rw [PowerSeries.coeff_zero_eq_constantCoeff, map_pow]
          have hR0 : constantCoeff (R - 1) = 0 := by simp [R]
          rw [hR0, zero_pow hd, smul_zero]
      have hQc : constantCoeff Q = 1 := by simp [Q]
      rw [map_add, hQc, hSc, map_zero]
      norm_num
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hne)
  -- Conclude `X ^ 3 * G = (1 - X ^ 2 - S) * (2 - 2 * X ^ 2)⁻¹`
  have hXG : X ^ 3 * G = (1 - X ^ 2 - S) * (2 - 2 * X ^ 2 : ℚ⟦X⟧)⁻¹ := by
    have hmul : (X ^ 3 * G) * (2 - 2 * X ^ 2) = 1 - X ^ 2 - S := by
      rw [← hQ_eq_S]
      dsimp only [Q]
      ring
    have hunit : constantCoeff (2 - 2 * X ^ 2 : ℚ⟦X⟧) ≠ 0 := by
      simp [map_ofNat]
    calc X ^ 3 * G
        = (X ^ 3 * G) * ((2 - 2 * X ^ 2) * (2 - 2 * X ^ 2 : ℚ⟦X⟧)⁻¹) := by
          rw [PowerSeries.mul_inv_cancel _ hunit, mul_one]
      _ = ((X ^ 3 * G) * (2 - 2 * X ^ 2)) * (2 - 2 * X ^ 2 : ℚ⟦X⟧)⁻¹ := by ring
      _ = (1 - X ^ 2 - S) * (2 - 2 * X ^ 2 : ℚ⟦X⟧)⁻¹ := by rw [hmul]
  unfold a
  rw [← hXG, coeff_X_pow_mul', if_pos (by omega), Nat.add_sub_cancel, hG_coeff n]

/-! ### Part 3: Recurrence over `ℤ` and initial values for `aName` -/

private lemma aName_rec (n : ℕ) (hn : 5 ≤ n) :
    ((n : ℤ) + 3) * (aName n : ℤ) + (-(n : ℤ) - 2) * (aName (n - 1) : ℤ)
      + (-2 * (n : ℤ) - 2) * (aName (n - 2) : ℤ) + (-2 * (n : ℤ) + 6) * (aName (n - 3) : ℤ)
      + ((n : ℤ) + 1) * (aName (n - 4) : ℤ) + (3 * (n : ℤ) - 6) * (aName (n - 5) : ℤ) = 0 := by
  have hq := parent_main n hn
  rw [← aName_eq_a n, ← aName_eq_a (n - 1), ← aName_eq_a (n - 2),
      ← aName_eq_a (n - 3), ← aName_eq_a (n - 4), ← aName_eq_a (n - 5)] at hq
  exact_mod_cast hq

private lemma aName_initial :
    aName 0 = 1 ∧ aName 1 = 1 ∧ aName 2 = 2 ∧ aName 3 = 3 ∧
      aName 4 = 5 ∧ aName 5 = 8 ∧ aName 6 = 14 := by
  have hc0 : catalan 0 = 1 := catalan_zero
  have hc1 : catalan 1 = 1 := catalan_one
  have hc2 : catalan 2 = 2 := catalan_two
  simp [aName, triA086617, Finset.sum_range_succ, hc0, hc1, hc2,
    Nat.choose_eq_zero_of_lt (show 1 < 3 by omega),
    Nat.choose_eq_zero_of_lt (show 1 < 4 by omega)]

end A108296C2

theorem OMA.solution : type_of% @OMA.S_oeis_a108296_c2.main :=
  ⟨A108296C2.parent_main,
   A108296C2.aName_eq_a,
   ⟨A108296C2.aName_rec, A108296C2.aName_initial⟩⟩
