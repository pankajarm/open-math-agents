import OMAStatements.S_oeis_a081672_c2

/-!
# Proof of `oeis-a081672-c2`

- `aEGF_eq_a`: Direct coefficient evaluation of `exp2Series - 1 + besselI0Series` showing
  `aEGF n = (a n : ℚ)` for all `n : ℕ`.
- `egf_ode`: Formal Bessel differential equation `D (D besselI0Series) * X + D besselI0Series
  - C 4 * besselI0Series * X = 0`, its derivative, and `D exp2Series = C 2 * exp2Series`
  combined to prove Robert Israel's corrected third-order ODE for `egf`.
- `aEGF_rec` and `parent_rec`: Extracting `[X^(n-2)]` from `egf_ode` yields Mathar's
  recurrence directly for `aEGF` (and hence for `a`, alongside the parent proof by
  `@GarnetCullet` PR 29788, shortened by `@jacksundaynature` PR 133332 and `@qitanda` PR 269797).
- `egf_literal_ode_ne`: Evaluating the constant term (`coeff 0`) shows the literal OEIS text
  without the leading `X` evaluates to `8 ≠ 0`.

Credit: `@pankajarm`; extending `oeis-a081672` by `@sntntHb` (statement, PR 10163),
`@GarnetCullet` (first proof, PR 29788), `@jacksundaynature` (shortener, PR 133332), and
`@qitanda` (shortener on main, PR 269797).
-/

namespace A081672C2

open PowerSeries OMA.S_oeis_a081672_c2

noncomputable abbrev D := d⁄dX ℚ

private lemma aEGF_eq_a (n : ℕ) : aEGF n = (a n : ℚ) := by
  unfold aEGF egf a
  rcases n with _ | n
  · simp [exp2Series, besselI0Series]
  · simp only [Nat.succ_ne_zero, ↓reduceIte, map_add, map_sub, coeff_one,
      sub_zero, exp2Series, besselI0Series, coeff_mk]
    have hfn : ((n + 1).factorial : ℚ) ≠ 0 := by positivity
    by_cases he : (n + 1) % 2 = 0
    · obtain ⟨k, hk⟩ : ∃ k, n + 1 = 2 * k := ⟨(n + 1) / 2, by omega⟩
      simp only [hk, show 2 * k % 2 = 0 by omega, ↓reduceIte, show 2 * k / 2 = k by omega]
      have hc := congrArg (Nat.cast (R := ℚ))
        (Nat.choose_mul_factorial_mul_factorial (show k ≤ 2 * k by omega))
      rw [show 2 * k - k = k by omega] at hc
      push_cast at hc ⊢
      have hfk : (k.factorial : ℚ) ≠ 0 := by positivity
      have hf2k : ((2 * k).factorial : ℚ) ≠ 0 := by positivity
      rw [mul_add, mul_div_cancel₀ _ hf2k, ← hc]
      field_simp
    · simp only [he, ↓reduceIte, add_zero, Int.cast_pow, Int.cast_ofNat]
      field_simp

private lemma D_exp2Series : D exp2Series = C 2 * exp2Series := by
  ext n
  rw [coeff_derivative, coeff_C_mul, exp2Series, coeff_mk, coeff_mk, pow_succ, Nat.factorial_succ]
  push_cast
  have hn : ((n : ℚ) + 1) ≠ 0 := by positivity
  have hf : (n.factorial : ℚ) ≠ 0 := by positivity
  field_simp

private lemma besselI0_ode :
    D (D besselI0Series) * X + D besselI0Series - C 4 * besselI0Series * X = 0 := by
  ext m
  rcases m with _ | m
  · simp only [map_zero, map_sub, map_add, coeff_zero_eq_constantCoeff_apply,
      map_mul, constantCoeff_X, mul_zero, zero_add, sub_zero]
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_derivative]
    simp [besselI0Series]
  · simp [coeff_derivative]
    by_cases hm : m % 2 = 0
    · obtain ⟨k, rfl⟩ : ∃ k, m = 2 * k := ⟨m / 2, by omega⟩
      have h1 : (2 * k + 1 + 1) % 2 = 0 := by omega
      have h2 : (2 * k) % 2 = 0 := by omega
      simp only [besselI0Series, coeff_mk, h1, h2, ↓reduceIte,
        show (2 * k + 1 + 1) / 2 = k + 1 by omega, show 2 * k / 2 = k by omega,
        Nat.factorial_succ k]
      push_cast
      have hf : (k.factorial : ℚ) ≠ 0 := by positivity
      have hk : ((k : ℚ) + 1) ≠ 0 := by positivity
      field_simp
      ring
    · have h1 : ¬ ((m + 1 + 1) % 2 = 0) := by omega
      simp [besselI0Series, hm, h1]

private lemma egf_ode :
    X * D (D (D egf)) - (2 * X - 2) * D (D egf) - (4 * X + 2) * D egf
      + (8 * X - 4) * egf + 8 * X - 4 = 0 := by
  have hb1 := besselI0_ode
  have hb2 : D (D (D besselI0Series)) * X + C 2 * D (D besselI0Series)
      - C 4 * D besselI0Series * X - C 4 * besselI0Series = 0 := by
    have h := congrArg D hb1
    simp only [map_zero, map_sub, map_add, Derivation.leibniz, derivative_X, derivative_C,
      mul_one, mul_zero, add_zero, smul_eq_mul] at h
    simp only [map_ofNat] at h ⊢
    linear_combination h
  have hd1 : D egf = C 2 * exp2Series + D besselI0Series := by
    rw [egf]
    simp [D_exp2Series]
  have hd2 : D (D egf) = C 4 * exp2Series + D (D besselI0Series) := by
    rw [hd1]
    simp only [map_add, Derivation.leibniz, derivative_C, smul_eq_mul, D_exp2Series]
    simp only [map_ofNat]
    ring
  have hd3 : D (D (D egf)) = C 8 * exp2Series + D (D (D besselI0Series)) := by
    rw [hd2]
    simp only [map_add, Derivation.leibniz, derivative_C, smul_eq_mul, D_exp2Series]
    simp only [map_ofNat]
    ring
  rw [hd3, hd2, hd1, egf]
  simp only [map_ofNat] at hb1 hb2 ⊢
  linear_combination hb2 - 2 * hb1

private lemma aEGF_rec : ∀ n : ℕ, 4 ≤ n →
    (n : ℚ) * aEGF n + 2 * (1 - (n : ℚ)) * aEGF (n - 1) + 4 * (1 - (n : ℚ)) * aEGF (n - 2)
      + 8 * ((n : ℚ) - 2) * aEGF (n - 3) = 0 := by
  intro n hn
  obtain ⟨k, rfl⟩ := le_iff_exists_add'.1 hn
  have hode :
      D (D (D egf)) * X - C 2 * D (D egf) * X + C 2 * D (D egf) - C 4 * D egf * X
        - C 2 * D egf + C 8 * egf * X - C 4 * egf + C 8 * X - C 4 = 0 := by
    simp only [map_ofNat]
    linear_combination egf_ode
  have hc := congrArg (coeff (k + 2)) hode
  simp [coeff_derivative] at hc
  simp only [show k + 4 - 1 = k + 3 by omega, show k + 4 - 2 = k + 2 by omega,
    show k + 4 - 3 = k + 1 by omega, aEGF, Nat.factorial_succ (k + 3),
    Nat.factorial_succ (k + 2), Nat.factorial_succ (k + 1)]
  push_cast at hc ⊢
  linear_combination ((k : ℚ) + 2) * ((k + 1).factorial : ℚ) * hc

private lemma parent_rec : ∀ n : ℕ, 4 ≤ n →
    (n : ℤ) * a n + 2 * (1 - (n : ℤ)) * a (n - 1) + 4 * (1 - (n : ℤ)) * a (n - 2)
      + 8 * ((n : ℤ) - 2) * a (n - 3) = 0 := by
  intro n hn
  have h := aEGF_rec n hn
  rw [aEGF_eq_a n, aEGF_eq_a (n - 1), aEGF_eq_a (n - 2), aEGF_eq_a (n - 3)] at h
  exact_mod_cast h

private lemma egf_literal_ode_ne :
    D (D (D egf)) - (2 * X - 2) * D (D egf) - (4 * X + 2) * D egf
      + (8 * X - 4) * egf + 8 * X - 4 ≠ 0 := by
  intro h
  have h0 := congrArg constantCoeff h
  simp only [map_zero, map_sub, map_add, map_mul, map_ofNat,
    ← coeff_zero_eq_constantCoeff_apply, coeff_derivative] at h0
  have he0 : coeff 0 egf = 1 := by simp [egf, exp2Series, besselI0Series]
  have he1 : coeff 1 egf = 2 := by simp [egf, exp2Series, besselI0Series]
  have he2 : coeff 2 egf = 3 := by simp [egf, exp2Series, besselI0Series]; norm_num
  have he3 : coeff 3 egf = 4 / 3 := by simp [egf, exp2Series, besselI0Series]; norm_num
  norm_num [he0, he1, he2, he3] at h0

end A081672C2

theorem OMA.solution : type_of% @OMA.S_oeis_a081672_c2.main :=
  ⟨A081672C2.parent_rec, A081672C2.aEGF_eq_a, A081672C2.aEGF_rec,
   A081672C2.egf_ode, A081672C2.egf_literal_ode_ne⟩
