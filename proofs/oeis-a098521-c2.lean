import OMAStatements.S_oeis_a098521_c2

/-!
# Proof of `oeis-a098521-c2`

- Part 1 (`parent_rec`): Mathar's fourth-order recurrence for the parent algebraic o.g.f.
  sequence `a`, preserved from `proofs/oeis-a098521.lean` (first proof PR 19491 by `@pattie7703`,
  shortened on main by `@PrimordialAA` and `@mikkolaaks0`).
- Part 2 (`aEGF_rec2`, `aEGF_rec4`): Formal Bessel differential equation for `besselHalfSeries`
  and induced ODE for `egf = expSeries * besselHalfSeries`, yielding the second-order recurrence
  for `aEGF` and, via an exact polynomial factorization, Mathar's fourth-order recurrence.
- Part 3 (`aEGF_eq_sum`): Closed-form binomial sum for `aEGF n` from Cauchy multiplication of
  `expSeries` and `besselHalfSeries`.
- Part 4 (`aEGF_eq_a`): Initial values `aEGF n = a n` for `n ≤ 3` and strong induction via
  Mathar's fourth-order recurrence.

Credit: `@pankajarm`; extending `oeis-a098521` by `@vivanpoddar` (statement, PR 17382),
`@pattie7703` (first proof, PR 19491), `@PrimordialAA` and `@mikkolaaks0` (proof shortenings).
-/

namespace A098521C2

open PowerSeries OMA.S_oeis_a098521_c2

noncomputable abbrev D := d⁄dX ℚ

private lemma ode (S V T : ℚ⟦X⟧) (q : T = V * S) :
    2 * S ^ 2 * V * D T = (2 * S ^ 2 * D V + V * D (S ^ 2)) * T := by
  rw [q]; simp; ring

private lemma S_sq : S ^ 2 = R := by
  have u : HasSubst (R - 1) := .of_constantCoeff_zero' (by simp [R])
  rw [S, ← coe_substAlgHom u, ← map_pow, sq, ← binomialSeries_add,
    show (1 / 2 : ℚ) + 1 / 2 = (1 : ℕ) by norm_num,
    binomialSeries_nat, pow_one, map_add, map_one, substAlgHom_X]
  ring

private lemma S_constantCoeff : constantCoeff S = 1 := by
  have hR : (R - 1).constantCoeff = 0 := by simp [R]
  have u : HasSubst (R - 1) := .of_constantCoeff_zero' hR
  have hf : (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ) - 1).constantCoeff = 0 := by
    simp [PowerSeries.binomialSeries]
  have h0 := PowerSeries.constantCoeff_subst_eq_zero hR
    (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ) - 1) hf
  rw [← coe_substAlgHom u, map_sub, map_one, coe_substAlgHom u, ← S] at h0
  simp only [map_sub, map_one] at h0
  change constantCoeff S - 1 = 0 at h0
  linarith

private lemma parent_rec : ∀ n : ℕ, 4 ≤ n →
    ((n : ℚ) + 2) * a n + (-4 * (n : ℚ) - 3) * a (n - 1) + (-6 * (n : ℚ) - 3) * a (n - 2)
      + (20 * (n : ℚ) - 29) * a (n - 3) + (21 * (n : ℚ) - 63) * a (n - 4) = 0 := by
  intro n hn
  obtain ⟨k, rfl⟩ := le_iff_exists_add'.1 hn
  unfold a
  generalize e : (_ * _⁻¹ : ℚ⟦X⟧) = A
  have q :
      -C 16 * D A + C 64 * D A * X + C 96 * D A * X ^ 2 - C 320 * D A * X ^ 3
        - C 336 * D A * X ^ 4 - C 16 * A + C 48 * A * X + C 144 * A * X ^ 2 + C 336 * A * X ^ 3 =
      -C 64 * X ^ 3 := by
    refine mul_left_cancel₀ (a := (-1 + 2 * X + 7 * X ^ 2 : ℚ⟦X⟧))
      (ne_of_apply_ne constantCoeff (by simp [map_ofNat])) ?_
    have h := ode S (1 - 2 * X - 3 * X ^ 2)
      (A * (8 - 16 * X - 56 * X ^ 2) - (-1 + 3 * X + 5 * X ^ 2 - 7 * X ^ 3))
      (by rw [← e, mul_assoc, PowerSeries.inv_mul_cancel]; ring; simp [map_ofNat])
    simp [S_sq, R, ← map_ofNat C] at h
    simp only [map_ofNat] at h ⊢
    linear_combination h
  have c := congrArg (coeff (k + 5)) q
  simp [coeff_mul_X_pow', coeff_derivative] at c ⊢
  linear_combination -1 / 16 * c

private lemma D_expSeries : D expSeries = expSeries := by
  ext n
  rw [coeff_derivative, expSeries, coeff_mk, coeff_mk, Nat.factorial_succ]
  push_cast
  have hn : ((n : ℚ) + 1) ≠ 0 := by positivity
  have hf : (n.factorial : ℚ) ≠ 0 := by positivity
  field_simp

private lemma bessel_ode :
    D (D besselHalfSeries) * X ^ 2 + D besselHalfSeries * X
      - (C 8 * besselHalfSeries * X ^ 2 + C 4 * besselHalfSeries) = 0 := by
  ext m
  rcases m with _ | _ | m
  · simp [besselHalfSeries]
  · simp [besselHalfSeries, coeff_mul_X_pow', coeff_derivative]
  · simp [coeff_mul_X_pow', coeff_derivative]
    by_cases hm : m % 2 = 0
    · obtain ⟨k, rfl⟩ : ∃ k, m = 2 * k := ⟨m / 2, by omega⟩
      rcases k with _ | k
      · simp [besselHalfSeries]; norm_num
      · have h1 : 2 ≤ 2 * (k + 1) + 2 ∧ (2 * (k + 1) + 2) % 2 = 0 := ⟨by omega, by omega⟩
        have h2 : 2 ≤ 2 * (k + 1) ∧ (2 * (k + 1)) % 2 = 0 := ⟨by omega, by omega⟩
        simp only [besselHalfSeries, coeff_mk, h1, h2, and_self, ↓reduceIte]
        have hd1 : (2 * (k + 1) + 2 - 2) / 2 = k + 1 := by omega
        have hd2 : (2 * (k + 1) - 2) / 2 = k := by omega
        rw [hd1, hd2, show k + 1 + 2 = (k + 2) + 1 by omega,
          Nat.factorial_succ k, Nat.factorial_succ (k + 2), pow_succ]
        push_cast
        have hf1 : (k.factorial : ℚ) ≠ 0 := by positivity
        have hf2 : ((k + 2).factorial : ℚ) ≠ 0 := by positivity
        have hk1 : ((k : ℚ) + 1) ≠ 0 := by positivity
        have hk3 : ((k : ℚ) + 3) ≠ 0 := by positivity
        field_simp
        ring
    · have h2 : ¬ (2 ≤ m ∧ m % 2 = 0) := by omega
      have h1 : ¬ ((m + 2) % 2 = 0) := by omega
      simp [besselHalfSeries, h1, h2]

private lemma egf_ode :
    D (D egf) * X ^ 2 + D egf * X - C 2 * D egf * X ^ 2
      - C 4 * egf - egf * X - C 7 * egf * X ^ 2 = 0 := by
  have h1 : D egf = expSeries * (besselHalfSeries + D besselHalfSeries) := by
    rw [egf]
    simp [D_expSeries]
    ring
  have h2 : D (D egf) = expSeries *
      (besselHalfSeries + 2 * D besselHalfSeries + D (D besselHalfSeries)) := by
    rw [h1]
    simp [D_expSeries]
    ring
  have h3 : D (D egf) * X ^ 2 + D egf * X - C 2 * D egf * X ^ 2
        - C 4 * egf - egf * X - C 7 * egf * X ^ 2 =
      expSeries * (D (D besselHalfSeries) * X ^ 2 + D besselHalfSeries * X
        - (C 8 * besselHalfSeries * X ^ 2 + C 4 * besselHalfSeries)) := by
    rw [h2, h1, egf]
    simp only [map_ofNat]
    ring
  rw [h3, bessel_ode, mul_zero]

private lemma aEGF_rec2 : ∀ n : ℕ, 2 ≤ n →
    ((n : ℚ) ^ 2 - 4) * aEGF n - (n : ℚ) * (2 * (n : ℚ) - 1) * aEGF (n - 1)
      - 7 * (n : ℚ) * ((n : ℚ) - 1) * aEGF (n - 2) = 0 := by
  intro n hn
  obtain ⟨k, rfl⟩ := le_iff_exists_add'.1 hn
  have hc := congrArg (coeff (k + 2)) egf_ode
  simp [coeff_mul_X_pow', coeff_derivative] at hc
  simp only [show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 = k by omega, aEGF,
    Nat.factorial_succ (k + 1), Nat.factorial_succ k]
  push_cast at hc ⊢
  linear_combination ((k : ℚ) + 2) * ((k : ℚ) + 1) * (k.factorial : ℚ) * hc

private lemma aEGF_rec4 : ∀ n : ℕ, 4 ≤ n →
    ((n : ℚ) + 2) * aEGF n + (-4 * (n : ℚ) - 3) * aEGF (n - 1) + (-6 * (n : ℚ) - 3) * aEGF (n - 2)
      + (20 * (n : ℚ) - 29) * aEGF (n - 3) + (21 * (n : ℚ) - 63) * aEGF (n - 4) = 0 := by
  intro n hn
  obtain ⟨k, rfl⟩ := le_iff_exists_add'.1 hn
  have r0 := aEGF_rec2 (k + 4) (by omega)
  have r1 := aEGF_rec2 (k + 3) (by omega)
  have r2 := aEGF_rec2 (k + 2) (by omega)
  simp only [show k + 4 - 1 = k + 3 by omega, show k + 4 - 2 = k + 2 by omega,
    show k + 4 - 3 = k + 1 by omega, show k + 4 - 4 = k by omega,
    show k + 3 - 1 = k + 2 by omega, show k + 3 - 2 = k + 1 by omega,
    show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 = k by omega] at r0 r1 r2 ⊢
  push_cast at r0 r1 r2 ⊢
  have hne : ((k : ℚ) + 2) ≠ 0 := by positivity
  apply mul_left_cancel₀ hne
  rw [mul_zero]
  linear_combination r0 - 2 * r1 - 3 * r2

private lemma aEGF_eq_sum (n : ℕ) :
    aEGF n = ∑ k ∈ Finset.range (n + 1),
      ((n.choose k * (n - k).choose (k + 2) * 2 ^ k : ℕ) : ℚ) := by
  rw [aEGF, egf, mul_comm expSeries besselHalfSeries, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => coeff i besselHalfSeries * coeff j expSeries),
    Finset.mul_sum, Nat.succ_eq_add_one]
  have hl :
      ∑ m ∈ Finset.range (n + 1),
        (n.factorial : ℚ) * (coeff m besselHalfSeries * coeff (n - m) expSeries) =
      ∑ m ∈ (Finset.range (n + 1)).filter (fun m => 2 ≤ m ∧ m % 2 = 0),
        (n.factorial : ℚ) * (coeff m besselHalfSeries * coeff (n - m) expSeries) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases hm : 2 ≤ m ∧ m % 2 = 0
    · simp [hm]
    · simp [hm, besselHalfSeries]
  have hr :
      ∑ k ∈ Finset.range (n + 1), ((n.choose k * (n - k).choose (k + 2) * 2 ^ k : ℕ) : ℚ) =
      ∑ k ∈ (Finset.range (n + 1)).filter (fun k => 2 * k + 2 ≤ n),
        ((n.choose k * (n - k).choose (k + 2) * 2 ^ k : ℕ) : ℚ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : 2 * k + 2 ≤ n
    · simp [hk]
    · simp only [hk, ↓reduceIte]
      rw [Nat.choose_eq_zero_of_lt (by omega : n - k < k + 2)]
      simp
  rw [hl, hr]
  symm
  refine Finset.sum_nbij (fun k => 2 * k + 2) ?_ ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
    omega
  · intro k₁ _ k₂ _ h
    dsimp only at h
    omega
  · intro m hm
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hm
    refine ⟨(m - 2) / 2, ?_, ?_⟩
    · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
      omega
    · dsimp only
      omega
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_range] at hk
    have hcond : 2 ≤ 2 * k + 2 ∧ (2 * k + 2) % 2 = 0 := ⟨by omega, by omega⟩
    simp only [expSeries, besselHalfSeries, coeff_mk, hcond, and_self, ↓reduceIte,
      show (2 * k + 2 - 2) / 2 = k by omega]
    have hc1 := congrArg (Nat.cast (R := ℚ))
      (Nat.choose_mul_factorial_mul_factorial (show k ≤ n by omega))
    have hc2 := congrArg (Nat.cast (R := ℚ))
      (Nat.choose_mul_factorial_mul_factorial (show k + 2 ≤ n - k by omega))
    rw [show n - k - (k + 2) = n - (2 * k + 2) by omega] at hc2
    push_cast at hc1 hc2 ⊢
    have hfac : (n.choose k : ℚ) * ((n - k).choose (k + 2) : ℚ) * (k.factorial : ℚ) *
        ((k + 2).factorial : ℚ) * ((n - (2 * k + 2)).factorial : ℚ) = (n.factorial : ℚ) := by
      linear_combination hc1 + (n.choose k : ℚ) * (k.factorial : ℚ) * hc2
    have hf1 : (k.factorial : ℚ) ≠ 0 := by positivity
    have hf2 : ((k + 2).factorial : ℚ) ≠ 0 := by positivity
    have hf3 : ((n - (2 * k + 2)).factorial : ℚ) ≠ 0 := by positivity
    rw [← hfac]
    field_simp

private lemma S_coeffs :
    coeff 0 S = 1 ∧ coeff 1 S = -1 ∧ coeff 2 S = -4 ∧
    coeff 3 S = -4 ∧ coeff 4 S = -12 ∧ coeff 5 S = -28 := by
  have h0 : coeff 0 S = 1 := by
    rw [coeff_zero_eq_constantCoeff, S_constantCoeff]
  have hsq : S * S = 1 - C 2 * X - C 7 * X ^ 2 := by
    rw [← sq, S_sq, R]
    simp only [map_ofNat]
  have hc (n : ℕ) :
      ∑ k ∈ Finset.range (n + 1), coeff k S * coeff (n - k) S =
        coeff n (1 - C 2 * X - C 7 * X ^ 2 : ℚ⟦X⟧) := by
    have h := congrArg (coeff n) hsq
    rw [PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i S * coeff j S)] at h
    exact h
  have c1 := hc 1
  have c2 := hc 2
  have c3 := hc 3
  have c4 := hc 4
  have c5 := hc 5
  simp [Finset.sum_range_succ] at c1 c2 c3 c4 c5
  simp only [← coeff_zero_eq_constantCoeff] at c1 c2 c3 c4 c5
  rw [h0] at c1
  have h1 : coeff 1 S = -1 := by linarith
  rw [h0, h1] at c2
  have h2 : coeff 2 S = -4 := by linarith
  rw [h0, h1, h2] at c3
  have h3 : coeff 3 S = -4 := by linarith
  rw [h0, h1, h2, h3] at c4
  have h4 : coeff 4 S = -12 := by linarith
  rw [h0, h1, h2, h3, h4] at c5
  have h5 : coeff 5 S = -28 := by linarith
  exact ⟨h0, h1, h2, h3, h4, h5⟩

private lemma a_init : a 0 = 0 ∧ a 1 = 0 ∧ a 2 = 1 ∧ a 3 = 3 := by
  obtain ⟨hs0, hs1, hs2, hs3, hs4, hs5⟩ := S_coeffs
  unfold a
  generalize e : (_ * _⁻¹ : ℚ⟦X⟧) = A
  have hA : C 8 * A - C 16 * (A * X) - C 56 * (A * X ^ 2) =
      -1 + C 3 * X + C 5 * X ^ 2 - C 7 * X ^ 3 + S - C 2 * (S * X) - C 3 * (S * X ^ 2) := by
    have h0 : A * (8 - 16 * X - 56 * X ^ 2 : ℚ⟦X⟧) =
        -1 + 3 * X + 5 * X ^ 2 - 7 * X ^ 3 + (1 - 2 * X - 3 * X ^ 2) * S := by
      rw [← e, mul_assoc, PowerSeries.inv_mul_cancel]
      · ring
      · simp [map_ofNat]
    simp only [map_ofNat]
    linear_combination h0
  have c0 := congrArg (coeff 0) hA
  have c1 := congrArg (coeff 1) hA
  have c2 := congrArg (coeff 2) hA
  have c3 := congrArg (coeff 3) hA
  have c4 := congrArg (coeff 4) hA
  have c5 := congrArg (coeff 5) hA
  simp [coeff_mul_X_pow'] at c0 c1 c2 c3 c4 c5
  simp only [← coeff_zero_eq_constantCoeff] at c0 c1 c2
  norm_num [hs0, hs1, hs2, hs3, hs4, hs5] at c0 c1 c2 c3 c4 c5
  have ha1 : coeff 1 A = 0 := by linarith
  have ha2 : coeff 2 A = 0 := by linarith
  have ha3 : coeff 3 A = 0 := by linarith
  have ha4 : coeff 4 A = 1 := by linarith
  have ha5 : coeff 5 A = 3 := by linarith
  exact ⟨ha2, ha3, ha4, ha5⟩

private lemma aEGF_eq_a (n : ℕ) : aEGF n = a n := by
  obtain ⟨ha0, ha1, ha2, ha3⟩ := a_init
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => rw [aEGF_eq_sum, ha0]; norm_num [Finset.sum_range_succ, Nat.choose]
    | 1 => rw [aEGF_eq_sum, ha1]; norm_num [Finset.sum_range_succ, Nat.choose]
    | 2 => rw [aEGF_eq_sum, ha2]; norm_num [Finset.sum_range_succ, Nat.choose]
    | 3 => rw [aEGF_eq_sum, ha3]; norm_num [Finset.sum_range_succ, Nat.choose]
    | k + 4 =>
      have h1 := aEGF_rec4 (k + 4) (by omega)
      have h2 := parent_rec (k + 4) (by omega)
      have i1 := ih (k + 3) (by omega)
      have i2 := ih (k + 2) (by omega)
      have i3 := ih (k + 1) (by omega)
      have i4 := ih k (by omega)
      simp only [show k + 4 - 1 = k + 3 by omega, show k + 4 - 2 = k + 2 by omega,
        show k + 4 - 3 = k + 1 by omega, show k + 4 - 4 = k by omega] at h1 h2
      rw [i1, i2, i3, i4] at h1
      have hne : (((k + 4 : ℕ) : ℚ) + 2) ≠ 0 := by positivity
      have hdiff : (((k + 4 : ℕ) : ℚ) + 2) * (aEGF (k + 4) - a (k + 4)) = 0 := by
        linear_combination h1 - h2
      exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hne)

end A098521C2

theorem OMA.solution : type_of% @OMA.S_oeis_a098521_c2.main :=
  ⟨A098521C2.parent_rec, A098521C2.aEGF_rec4, A098521C2.aEGF_rec2,
   A098521C2.aEGF_eq_a, A098521C2.aEGF_eq_sum⟩
