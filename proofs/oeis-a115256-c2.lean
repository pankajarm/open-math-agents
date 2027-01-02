import OMAStatements.S_oeis_a115256_c2

/-!
# Proof of `oeis-a115256-c2`

Proves:
1. The combinatorial factorization `diagGF = F1 * F2 * F3` via the bijection
   `(k, j) ↦ (j, k - j)` between the diagonal-sum domain `{2k + j ≤ n, j ≤ k}` and
   `{3j + 2b ≤ n}`.
2. The algebraic identities `(1 - 4*X) * F1^2 = 1`, `(1 - 4*X^2) * F2^2 = 1`, and
   `(1 - X^3) * F3 = 1` in `PowerSeries ℚ`, whence `diagGF = S * P⁻¹` and `(diagSum n : ℚ) = a n`.
3. Mathar's sixth-order linear recurrence for both `a` and `diagSum`, adapting the parent
   differential-equation proof on `main`.

Credit: `@pankajarm`; extending `oeis-a115256` by `@vivanpoddar` (statement, PR 18745),
`@caa1982` (first proof, PR 33217), `@kristianstoyl` (PR 57100), `@czm111111` (PR 379312),
and `@Ixionnyu` (PR 402755).
-/

namespace A115256C2

open PowerSeries OMA.S_oeis_a115256_c2

private noncomputable def F1 : ℚ⟦X⟧ :=
  PowerSeries.mk fun m => ((2 * m).choose m : ℚ)

private noncomputable def F2 : ℚ⟦X⟧ :=
  PowerSeries.mk fun m => if m % 2 = 0 then ((2 * (m / 2)).choose (m / 2) : ℚ) else 0

private noncomputable def F3 : ℚ⟦X⟧ :=
  PowerSeries.mk fun m => if m % 3 = 0 then (1 : ℚ) else 0

private lemma eq_one_of_deriv_zero {g : ℚ⟦X⟧}
    (hc : constantCoeff g = 1) (hd : d⁄dX ℚ g = 0) : g = 1 := by
  ext n
  cases n with
  | zero =>
    simpa [PowerSeries.coeff_zero_eq_constantCoeff] using hc
  | succ m =>
    have h0 : coeff m (d⁄dX ℚ g) = 0 := by rw [hd, map_zero]
    rw [coeff_derivative] at h0
    have hne : ((m + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    have hcoeff : coeff (m + 1) g = 0 := by
      have : coeff (m + 1) g * ((m + 1 : ℕ) : ℚ) = 0 := by simpa [mul_comm] using h0
      exact (mul_eq_zero.mp this).resolve_right hne
    simp [hcoeff]

private lemma choose_central_step (m : ℕ) :
    ((m + 1 : ℕ) : ℚ) * ((2 * (m + 1)).choose (m + 1) : ℚ) =
      (2 * (2 * (m : ℚ) + 1)) * ((2 * m).choose m : ℚ) := by
  have hnat : (m + 1) * Nat.centralBinom (m + 1) = 2 * (2 * m + 1) * Nat.centralBinom m :=
    Nat.succ_mul_centralBinom_succ m
  have hq : (((m + 1) * (2 * (m + 1)).choose (m + 1) : ℕ) : ℚ) =
      ((2 * (2 * m + 1) * (2 * m).choose m : ℕ) : ℚ) := by
    exact_mod_cast hnat
  push_cast at hq ⊢
  linarith

private lemma F1_sq : (1 - 4 * X) * F1 ^ 2 = 1 := by
  apply eq_one_of_deriv_zero
  · simp [F1]
  · have hode : (1 - 4 * X) * d⁄dX ℚ F1 - 2 * F1 = 0 := by
      ext m
      have h1 : coeff m ((1 - 4 * X) * d⁄dX ℚ F1 - 2 * F1) =
          coeff m (d⁄dX ℚ F1) - 4 * coeff m (X * d⁄dX ℚ F1) - 2 * coeff m F1 := by
        rw [show (1 - 4 * X) * d⁄dX ℚ F1 - 2 * F1 =
            d⁄dX ℚ F1 - C 4 * (X * d⁄dX ℚ F1) - C 2 * F1 by
          simp only [map_ofNat]; ring]
        simp only [map_sub, coeff_C_mul]
      rw [h1, map_zero]
      cases m with
      | zero =>
        simp [coeff_derivative, F1, coeff_zero_X_mul]
      | succ k =>
        rw [coeff_succ_X_mul, coeff_derivative, coeff_derivative]
        simp only [F1, coeff_mk]
        have hstep := choose_central_step (k + 1)
        push_cast at hstep ⊢
        linarith
    have hderiv : d⁄dX ℚ ((1 - 4 * X) * F1 ^ 2) =
        2 * F1 * ((1 - 4 * X) * d⁄dX ℚ F1 - 2 * F1) := by
      simp [sq, ← map_ofNat C]
      simp only [map_ofNat]
      ring
    rw [hderiv, hode, mul_zero]

private lemma F2_sq : (1 - 4 * X ^ 2) * F2 ^ 2 = 1 := by
  apply eq_one_of_deriv_zero
  · simp [F2]
  · have hode : (1 - 4 * X ^ 2) * d⁄dX ℚ F2 - 4 * X * F2 = 0 := by
      ext m
      have h1 : coeff m ((1 - 4 * X ^ 2) * d⁄dX ℚ F2 - 4 * X * F2) =
          coeff m (d⁄dX ℚ F2) - 4 * coeff m (X ^ 2 * d⁄dX ℚ F2) - 4 * coeff m (X * F2) := by
        rw [show (1 - 4 * X ^ 2) * d⁄dX ℚ F2 - 4 * X * F2 =
            d⁄dX ℚ F2 - C 4 * (X ^ 2 * d⁄dX ℚ F2) - C 4 * (X * F2) by
          simp only [map_ofNat]; ring]
        simp only [map_sub, coeff_C_mul]
      rw [h1, map_zero]
      rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
      · have hodd1 : (2 * k + 1) % 2 ≠ 0 := by omega
        rw [coeff_derivative, coeff_X_pow_mul']
        simp only [F2, coeff_mk, hodd1, ↓reduceIte]
        cases k with
        | zero =>
          simp [coeff_zero_X_mul]
        | succ j =>
          have h2 : 2 ≤ 2 * (j + 1) := by omega
          have hsub1 : 2 * (j + 1) - 2 = 2 * j := by omega
          have hsub2 : 2 * (j + 1) = (2 * j + 1) + 1 := by omega
          have hodd2 : (2 * j + 1) % 2 ≠ 0 := by omega
          rw [if_pos h2, hsub1, coeff_derivative, hsub2, coeff_succ_X_mul]
          simp only [coeff_mk, hodd2, ↓reduceIte, zero_mul, mul_zero, sub_self]
      · have hev1 : (2 * k + 1 + 1) % 2 = 0 := by omega
        have hdiv1 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
        have hev2 : (2 * k) % 2 = 0 := by omega
        have hdiv2 : (2 * k) / 2 = k := by omega
        rw [coeff_derivative, coeff_X_pow_mul', coeff_succ_X_mul]
        cases k with
        | zero =>
          simp only [F2, coeff_mk]
          norm_num
        | succ j =>
          have h2 : 2 ≤ 2 * (j + 1) + 1 := by omega
          have hsub : 2 * (j + 1) + 1 - 2 = 2 * j + 1 := by omega
          have hsub1 : 2 * j + 1 + 1 = 2 * (j + 1) := by omega
          rw [if_pos h2, hsub, coeff_derivative, hsub1]
          simp only [F2, coeff_mk, hev1, hdiv1, hev2, hdiv2, ↓reduceIte]
          have hstep := choose_central_step (j + 1)
          push_cast at hstep ⊢
          linarith
    have hderiv : d⁄dX ℚ ((1 - 4 * X ^ 2) * F2 ^ 2) =
        2 * F2 * ((1 - 4 * X ^ 2) * d⁄dX ℚ F2 - 4 * X * F2) := by
      simp [sq, ← map_ofNat C]
      simp only [map_ofNat]
      ring
    rw [hderiv, hode, mul_zero]

private lemma F3_mul : (1 - X ^ 3) * F3 = 1 := by
  ext n
  have h1 : coeff n ((1 - X ^ 3) * F3) = coeff n F3 - coeff n (X ^ 3 * F3) := by
    rw [sub_mul, one_mul, map_sub]
  rw [h1, coeff_X_pow_mul']
  match n with
  | 0 => simp [F3]
  | 1 => simp [F3]
  | 2 => simp [F3]
  | n + 3 =>
    have hge : 3 ≤ n + 3 := by omega
    have hmod : (n + 3) % 3 = n % 3 := by omega
    rw [if_pos hge, show n + 3 - 3 = n by omega]
    simp only [F3, coeff_mk, hmod, sub_self, coeff_one]
    simp

private lemma coeff_F1_mul_F2 (m : ℕ) :
    coeff m (F1 * F2) =
      ∑ b ∈ Finset.range (m / 2 + 1),
        ((2 * (m - 2 * b)).choose (m - 2 * b) : ℚ) * ((2 * b).choose b : ℚ) := by
  rw [mul_comm F1 F2, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i F2 * coeff j F1) m]
  have hzero : ∀ r ∈ Finset.range (m + 1), r % 2 ≠ 0 →
      coeff r F2 * coeff (m - r) F1 = 0 := by
    intro r _ hr
    simp [F2, hr]
  rw [← Finset.sum_filter_of_ne (p := fun r => r % 2 = 0)
    (fun r hr hne => by
      by_contra hodd
      exact hne (hzero r hr hodd))]
  refine Finset.sum_nbij' (fun r => r / 2) (fun b => 2 * b) ?_ ?_ ?_ ?_ ?_
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_range] at hr ⊢
    omega
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_range] at hb ⊢
    omega
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_range] at hr
    omega
  · intro b _
    omega
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_range] at hr
    have h2 : 2 * (r / 2) = r := by omega
    simp only [F1, F2, coeff_mk, hr.2, ↓reduceIte, h2]
    ring

private lemma coeff_F1_F2_F3 (n : ℕ) :
    coeff n (F1 * F2 * F3) = (diagSum n : ℚ) := by
  rw [mul_comm (F1 * F2) F3, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i F3 * coeff j (F1 * F2)) n]
  have hzero : ∀ r ∈ Finset.range (n + 1), r % 3 ≠ 0 →
      coeff r F3 * coeff (n - r) (F1 * F2) = 0 := by
    intro r _ hr
    simp [F3, hr]
  rw [← Finset.sum_filter_of_ne (p := fun r => r % 3 = 0)
    (fun r hr hne => by
      by_contra hne3
      exact hne (hzero r hr hne3))]
  have hstep1 :
      ∑ r ∈ (Finset.range (n + 1)).filter (fun r => r % 3 = 0),
        coeff r F3 * coeff (n - r) (F1 * F2) =
      ∑ j ∈ Finset.range (n / 3 + 1),
        ∑ b ∈ Finset.range ((n - 3 * j) / 2 + 1),
          ((2 * (n - 3 * j - 2 * b)).choose (n - 3 * j - 2 * b) : ℚ) *
            ((2 * b).choose b : ℚ) := by
    refine Finset.sum_nbij' (fun r => r / 3) (fun j => 3 * j) ?_ ?_ ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_range] at hr ⊢
      omega
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
      omega
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_range] at hr
      omega
    · intro j _
      omega
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_range] at hr
      have h3 : 3 * (r / 3) = r := by omega
      simp [F3, hr.2, coeff_F1_mul_F2, h3]
  rw [hstep1]
  unfold diagSum corrTri
  push_cast
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij'
    (fun p : Σ _ : ℕ, ℕ => (⟨p.2 + p.1, p.1⟩ : Σ _ : ℕ, ℕ))
    (fun q : Σ _ : ℕ, ℕ => (⟨q.2, q.1 - q.2⟩ : Σ _ : ℕ, ℕ)) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢
    omega
  · intro q hq
    simp only [Finset.mem_sigma, Finset.mem_range] at hq ⊢
    omega
  · intro p _
    rcases p with ⟨j, b⟩
    dsimp only
    rw [Nat.add_sub_cancel]
  · intro q hq
    rcases q with ⟨k, j⟩
    simp only [Finset.mem_sigma, Finset.mem_range] at hq
    have hkj : j ≤ k := le_trans (Nat.lt_succ_iff.mp hq.2) (min_le_left _ _)
    dsimp only
    rw [Nat.sub_add_cancel hkj]
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_range] at hp
    have h1 : p.2 + p.1 - p.1 = p.2 := by omega
    have h2 : n - (p.2 + p.1) - (p.2 + p.1) - p.1 = n - 3 * p.1 - 2 * p.2 := by omega
    simp only [h1, h2]
    ring

private lemma diagGF_eq_prod : diagGF = F1 * F2 * F3 := by
  ext n
  rw [coeff_F1_F2_F3]
  simp [diagGF]

private lemma S_sq : S ^ 2 = R := by
  have u : HasSubst (R - 1) := .of_constantCoeff_zero' (by simp [R])
  rw [S, sq, ← subst_mul u, ← binomialSeries_add, add_halves,
    ← Nat.cast_one (R := ℚ), binomialSeries_nat]
  simp [← coe_substAlgHom u, substAlgHom_X]

private lemma diagGF_identities :
    diagGF * S * (1 - X ^ 3) = 1 ∧
    diagGF ^ 2 * (1 - 4 * X) * (1 - 4 * X ^ 2) * (1 - X ^ 3) ^ 2 = 1 ∧
    (∀ n : ℕ, (diagSum n : ℚ) = a n) := by
  have hsq : diagGF ^ 2 * (1 - 4 * X) * (1 - 4 * X ^ 2) * (1 - X ^ 3) ^ 2 = 1 := by
    rw [diagGF_eq_prod]
    calc
      (F1 * F2 * F3) ^ 2 * (1 - 4 * X) * (1 - 4 * X ^ 2) * (1 - X ^ 3) ^ 2
          = ((1 - 4 * X) * F1 ^ 2) * ((1 - 4 * X ^ 2) * F2 ^ 2) * ((1 - X ^ 3) * F3) ^ 2 := by
            ring
      _ = 1 := by rw [F1_sq, F2_sq, F3_mul]; ring
  have hRfact : R = (1 - 4 * X) * (1 - 4 * X ^ 2) := by unfold R; ring
  have hprod_sq : (diagGF * S * (1 - X ^ 3)) ^ 2 = 1 := by
    calc
      (diagGF * S * (1 - X ^ 3)) ^ 2
          = diagGF ^ 2 * S ^ 2 * (1 - X ^ 3) ^ 2 := by ring
      _ = diagGF ^ 2 * (1 - 4 * X) * (1 - 4 * X ^ 2) * (1 - X ^ 3) ^ 2 := by
            rw [S_sq, hRfact]; ring
      _ = 1 := hsq
  have hccS : constantCoeff S = 1 := by
    have hR0 : (R - 1).constantCoeff = 0 := by simp [R]
    have u : HasSubst (R - 1) := .of_constantCoeff_zero' hR0
    have hf : (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ) - 1).constantCoeff = 0 := by
      simp [PowerSeries.binomialSeries]
    have h0 := PowerSeries.constantCoeff_subst_eq_zero hR0
      (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ) - 1) hf
    rw [← coe_substAlgHom u, map_sub, map_one, coe_substAlgHom u, ← S] at h0
    simp only [map_sub, map_one] at h0
    change constantCoeff S - 1 = 0 at h0
    linarith
  have hccG : constantCoeff diagGF = 1 := by
    simp [diagGF, diagSum, corrTri]
  have hcc_add : constantCoeff (diagGF * S * (1 - X ^ 3) + 1) = 2 := by
    simp [hccG, hccS]
    norm_num
  have hu_add : IsUnit (diagGF * S * (1 - X ^ 3) + 1) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [hcc_add]; norm_num)
  have hmul : (diagGF * S * (1 - X ^ 3) - 1) * (diagGF * S * (1 - X ^ 3) + 1) = 0 := by
    linear_combination hprod_sq
  have hrel : diagGF * S * (1 - X ^ 3) = 1 := by
    have hsub : diagGF * S * (1 - X ^ 3) - 1 = 0 :=
      hu_add.mul_left_eq_zero.mp hmul
    exact sub_eq_zero.mp hsub
  have ha_eq : ∀ n : ℕ, (diagSum n : ℚ) = a n := by
    set P := (1 - 4 * X - 4 * X ^ 2 + 15 * X ^ 3 + 4 * X ^ 4 + 4 * X ^ 5 - 16 * X ^ 6 : ℚ⟦X⟧)
    have hP : P = (1 - X ^ 3) * R := by unfold P R; ring
    have hgf_eq : diagGF = S * P⁻¹ := by
      have h1 : diagGF * P = S := by
        calc
          diagGF * P = (diagGF * S * (1 - X ^ 3)) * S := by
            rw [hP, ← S_sq]; ring
          _ = S := by rw [hrel, one_mul]
      have hPinv : P * P⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by simp [P])
      calc
        diagGF = diagGF * (P * P⁻¹) := by rw [hPinv, mul_one]
        _ = (diagGF * P) * P⁻¹ := by ring
        _ = S * P⁻¹ := by rw [h1]
    intro n
    unfold a
    rw [← hgf_eq]
    simp [diagGF]
  exact ⟨hrel, hsq, ha_eq⟩

private lemma parent_rec : ∀ n : ℕ, 6 ≤ n →
    (n : ℚ) * a n + (-4 * (n : ℚ) + 2) * a (n - 1) + (-4 * (n : ℚ) + 4) * a (n - 2)
      + (15 * (n : ℚ) - 24) * a (n - 3) + (4 * (n : ℚ) - 2) * a (n - 4)
      + (4 * (n : ℚ) - 4) * a (n - 5) + (-16 * (n : ℚ) + 24) * a (n - 6) = 0 := by
  intro n hn
  obtain ⟨k, rfl⟩ := le_iff_exists_add'.1 hn
  unfold a
  set P := (1 - 4 * X - 4 * X ^ 2 + 15 * X ^ 3 + 4 * X ^ 4 + 4 * X ^ 5 - 16 * X ^ 6 : ℚ⟦X⟧)
  set A := S * P⁻¹
  have e : A * S * (1 - X ^ 3) = 1 := by
    calc
      _ = P⁻¹ * ((1 - X ^ 3) * S ^ 2) := by unfold A; ring
      _ = 1 := by
        rw [S_sq, show (1 - X ^ 3) * R = P by unfold R P; ring]
        exact PowerSeries.inv_mul_cancel _ (by simp [P])
  have q : 2 * ((1 - X ^ 3) * (R * d⁄dX ℚ A)) +
      ((1 - X ^ 3) * d⁄dX ℚ R - 6 * X ^ 2 * R) * A = 0 := by
    have h := congr(d⁄dX ℚ $e)
    rw [← S_sq]
    simp at h ⊢
    linear_combination 2 * S * h
  have c := congr(coeff (k + 5) $q)
  cases k <;> simp [R, ← map_ofNat C, sub_mul, add_mul,
    pow_succ, mul_assoc, coeff_derivative] at c ⊢ <;>
    linear_combination c / 2

end A115256C2

theorem OMA.solution : type_of% @OMA.S_oeis_a115256_c2.main := by
  obtain ⟨hrel, hsq, ha_eq⟩ := A115256C2.diagGF_identities
  have hrec := A115256C2.parent_rec
  refine ⟨hrec, ?_, ha_eq, hrel, hsq⟩
  intro n hn
  simpa [ha_eq] using hrec n hn
