import OMAStatements.S_oeis_a097192_c2

/-!
# Proof of `oeis-a097192-c2`

- `parent_rec`: Mathar's recurrence for any `G : ℚ⟦X⟧` with `G^9 * (1 - 27 * X)^8 = 1`,
  preserved from `proofs/oeis-a097192.lean` (first proof PR 33128 by `@Genbox`, shortened on
  main by `@AlfredMelson` PR 127256, `@GLS114` PR 189274, and `@Ixionnyu` PR 384031).
- `lagrange_coeff`: Pure formal power series Lagrange inversion identity: for any `Q : ℚ⟦X⟧`
  with `constantCoeff Q = 1`, `A = Q⁻¹`, `φ = X * Q`, and any `G : ℚ⟦X⟧`,
  `coeff n (G.subst φ * d⁄dX ℚ φ * A ^ (n + 1)) = coeff n G`.
- Applying `lagrange_coeff` to `Q = (1 / 9) * ∑_{j < 9} (1 - 3 * X)^j` (so `27 * X * Q =
  1 - (1 - 3 * X)^9`, `φ = (1 - (1 - 3 * X)^9) / 27`, `φ' = (1 - 3 * X)^8`):
  1. With `G = (1 - 27 * X)⁻¹`: proves `rowPolyEval A n (1 / 3) = 9^n` for all `n` (existence).
  2. With `G = (binomialSeries ℚ (-8 / 9)).subst (-27 * X)`: proves `mainDiag A n = coeff n G`,
     hence `(mk (mainDiag A))^9 * (1 - 27 * X)^8 = 1` and Mathar's recurrence for `mainDiag A`.
- `pow_coeff_diff`: Coefficient-by-coefficient uniqueness lemma proving both uniqueness of
  `IsA097191` and `H^9 = 1 ∧ constantCoeff H = 1 → H = 1`.

Credit: `@pankajarm`; extending `oeis-a097192` by `@ivillar` (statement, PR 18259), `@Genbox`
(first proof, PR 33128), `@AlfredMelson` (shortener, PR 127256), `@GLS114` (shortener,
PR 189274), and `@Ixionnyu` (shortener on main, PR 384031).
-/

namespace A097192C2

open PowerSeries OMA.S_oeis_a097192_c2

noncomputable abbrev D := d⁄dX ℚ

private lemma parent_rec : ∀ G : ℚ⟦X⟧, coeff 0 G = 1 →
    G ^ 9 * (1 - 27 * X) ^ 8 = 1 →
    ∀ n : ℕ, 1 ≤ n →
      ((n : ℚ)) * coeff n G + (3 - 27 * (n : ℚ)) * coeff (n - 1) G = 0 := by
  rintro G _ hG (_ | m) hn
  · omega
  have hd := congrArg D hG
  simp [Derivation.leibniz, ← map_ofNat C] at hd
  simp only [map_ofNat] at hd
  have key : 9 * D G = 216 * G + 243 * (X * D G) := by
    linear_combination G * (1 - 27 * X) * hd -
      (9 * ((1 - 27 * X) * D G - 24 * G)) * hG
  apply_fun coeff m at key
  cases m <;> simp [← map_ofNat C, coeff_derivative] at key ⊢ <;> linarith

private lemma pow_coeff_eq_lt {F₁ F₂ : ℚ⟦X⟧} {n : ℕ}
    (hlt : ∀ k < n, coeff k F₁ = coeff k F₂) :
    ∀ m k : ℕ, k < n → coeff k (F₁ ^ m) = coeff k (F₂ ^ m) := by
  intro m
  induction m with
  | zero => intro k _; simp
  | succ m ih =>
    intro k hk
    rw [pow_succ, pow_succ, PowerSeries.coeff_mul, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i (F₁ ^ m) * coeff j F₁),
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i (F₂ ^ m) * coeff j F₂)]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.mem_range] at hp
    rw [ih p (by omega), hlt (k - p) (by omega)]

private lemma pow_coeff_diff {F₁ F₂ : ℚ⟦X⟧} {n : ℕ} (hn : 1 ≤ n)
    (h0₁ : constantCoeff F₁ = 1) (h0₂ : constantCoeff F₂ = 1)
    (hlt : ∀ k < n, coeff k F₁ = coeff k F₂) :
    ∀ m : ℕ, coeff n (F₁ ^ m) - coeff n (F₂ ^ m) = (m : ℚ) * (coeff n F₁ - coeff n F₂) := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, pow_succ, PowerSeries.coeff_mul, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i (F₁ ^ m) * coeff j F₁),
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i (F₂ ^ m) * coeff j F₂),
      ← Finset.sum_sub_distrib, Nat.succ_eq_add_one, Finset.sum_range_succ]
    obtain ⟨r, rfl⟩ : ∃ r, n = r + 1 := ⟨n - 1, by omega⟩
    rw [Finset.sum_range_succ']
    have hmid : ∑ k ∈ Finset.range r,
        (coeff (k + 1) (F₁ ^ m) * coeff (r + 1 - (k + 1)) F₁ -
          coeff (k + 1) (F₂ ^ m) * coeff (r + 1 - (k + 1)) F₂) = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      rw [Finset.mem_range] at hk
      rw [pow_coeff_eq_lt hlt m (k + 1) (by omega), hlt (r + 1 - (k + 1)) (by omega), sub_self]
    have h0m1 : constantCoeff (F₁ ^ m) = 1 := by rw [map_pow, h0₁, one_pow]
    have h0m2 : constantCoeff (F₂ ^ m) = 1 := by rw [map_pow, h0₂, one_pow]
    rw [hmid, zero_add, Nat.sub_zero, Nat.sub_self,
      coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply,
      coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply,
      h0₁, h0₂, h0m1, h0m2, one_mul, one_mul, mul_one, mul_one]
    push_cast
    linear_combination ih

private lemma eq_one_of_pow_nine {H : ℚ⟦X⟧} (h0 : constantCoeff H = 1) (h9 : H ^ 9 = 1) :
    H = 1 := by
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | n
    · simp [coeff_zero_eq_constantCoeff_apply, h0]
    · have hd := pow_coeff_diff (F₁ := H) (F₂ := 1) (n := n + 1) (by omega) h0 (by simp) ih 9
      rw [h9, one_pow, sub_self] at hd
      push_cast at hd
      linarith

private lemma lagrange_monomial {Q : ℚ⟦X⟧} (hQ0 : constantCoeff Q = 1) (n k : ℕ) :
    coeff n ((X * Q) ^ k * D (X * Q) * Q⁻¹ ^ (n + 1)) = if k = n then 1 else 0 := by
  have hQinv : Q * Q⁻¹ = 1 := PowerSeries.mul_inv_cancel Q (by rw [hQ0]; exact one_ne_zero)
  have hA0 : constantCoeff Q⁻¹ = 1 := by
    have h := congrArg constantCoeff hQinv
    simp only [map_mul, map_one, hQ0, one_mul] at h
    exact h
  have hD : D (X * Q) = Q + X * D Q := by
    simp [Derivation.leibniz]
    ring
  by_cases hgt : n < k
  · rw [if_neg (by omega), mul_pow, mul_assoc, mul_assoc, coeff_X_pow_mul']
    simp [show ¬ (k ≤ n) by omega]
  · by_cases heq : k = n
    · subst heq
      rw [if_pos rfl, mul_pow, mul_assoc, mul_assoc, coeff_X_pow_mul']
      simp only [le_refl, ↓reduceIte, Nat.sub_self, coeff_zero_eq_constantCoeff_apply]
      rw [hD]
      simp [map_mul, map_add, map_pow, hQ0, hA0]
    · rw [if_neg heq]
      obtain ⟨m, hm⟩ : ∃ m, n = k + (m + 1) := ⟨n - k - 1, by omega⟩
      have hQA : Q ^ k * Q⁻¹ ^ (n + 1) = Q⁻¹ ^ (m + 2) := by
        rw [hm, show k + (m + 1) + 1 = k + (m + 2) by omega, pow_add, ← mul_assoc, ← mul_pow,
          hQinv, one_pow, one_mul]
      have hDQ : Q⁻¹ ^ 2 * D Q = -D Q⁻¹ := by
        have h := congrArg D hQinv
        simp only [Derivation.leibniz, Derivation.map_one_eq_zero, smul_eq_mul] at h
        have h2 : Q⁻¹ * (Q * D Q⁻¹ + Q⁻¹ * D Q) = 0 := by
          linear_combination Q⁻¹ * h
        have h3 : (Q⁻¹ * Q) * D Q⁻¹ + Q⁻¹ ^ 2 * D Q = 0 := by
          linear_combination h2
        rw [mul_comm Q⁻¹ Q, hQinv, one_mul] at h3
        linear_combination h3
      have hDAm : D (Q⁻¹ ^ (m + 1)) = ((m + 1 : ℕ) : ℚ) • (Q⁻¹ ^ m * D Q⁻¹) := by
        rw [Derivation.leibniz_pow, Nat.cast_smul_eq_nsmul]
        simp
      have hkey : ((m + 1 : ℕ) : ℚ) • ((X * Q) ^ k * D (X * Q) * Q⁻¹ ^ (n + 1)) =
          ((m + 1 : ℕ) : ℚ) • (X ^ k * Q⁻¹ ^ (m + 1)) - X ^ (k + 1) * D (Q⁻¹ ^ (m + 1)) := by
        have h1 : (X * Q) ^ k * D (X * Q) * Q⁻¹ ^ (n + 1) =
            X ^ k * (Q ^ k * Q⁻¹ ^ (n + 1)) * (Q + X * D Q) := by
          rw [mul_pow, hD]; ring
        rw [h1, hQA]
        have h2 : Q⁻¹ ^ (m + 2) * Q = Q⁻¹ ^ (m + 1) := by
          rw [pow_succ, mul_assoc, mul_comm Q⁻¹ Q, hQinv, mul_one]
        have h3 : Q⁻¹ ^ (m + 2) * D Q = -(Q⁻¹ ^ m * D Q⁻¹) := by
          rw [show m + 2 = m + 2 by rfl, pow_add, mul_assoc, hDQ]; ring
        rw [mul_add, mul_assoc (X ^ k), h2, show X ^ k * Q⁻¹ ^ (m + 2) * (X * D Q) =
          X ^ (k + 1) * (Q⁻¹ ^ (m + 2) * D Q) by rw [pow_succ]; ring, h3, hDAm]
        simp only [Algebra.smul_def, map_natCast]
        ring
      have hc := congrArg (coeff n) hkey
      simp only [map_sub, map_smul, coeff_X_pow_mul', smul_eq_mul] at hc
      rw [hm] at hc
      simp only [show k ≤ k + (m + 1) by omega, show k + 1 ≤ k + (m + 1) by omega, ↓reduceIte,
        show k + (m + 1) - k = m + 1 by omega, show k + (m + 1) - (k + 1) = m by omega,
        coeff_derivative] at hc
      push_cast at hc
      have hne : ((m : ℚ) + 1) ≠ 0 := by positivity
      have hzero : ((m : ℚ) + 1) * coeff (k + (m + 1)) ((X * Q) ^ k * D (X * Q) * Q⁻¹ ^ (k + (m + 1) + 1)) = 0 := by
        linear_combination hc
      rw [hm]
      exact (mul_eq_zero.mp hzero).resolve_left hne

private lemma lagrange_coeff {Q : ℚ⟦X⟧} (hQ0 : constantCoeff Q = 1) (G : ℚ⟦X⟧) (n : ℕ) :
    coeff n (G.subst (X * Q) * D (X * Q) * Q⁻¹ ^ (n + 1)) = coeff n G := by
  have hphi0 : constantCoeff (X * Q) = 0 := by simp
  have hu : HasSubst (X * Q) := .of_constantCoeff_zero' hphi0
  -- Decompose G = ∑_{k ≤ n} C (coeff k G) * X^k + X^(n+1) * R
  let P : ℚ⟦X⟧ := ∑ k ∈ Finset.range (n + 1), C (coeff k G) * X ^ k
  have hdiff : ∀ k < n + 1, coeff k (G - P) = 0 := by
    intro k hk
    rw [map_sub, map_sum]
    have hP : ∑ j ∈ Finset.range (n + 1), coeff k (C (coeff j G) * X ^ j) = coeff k G := by
      rw [Finset.sum_eq_single k]
      · simp [coeff_X_pow]
      · intro j _ hjk
        simp [coeff_C_mul, coeff_X_pow, Ne.symm hjk]
      · intro h; exact absurd (Finset.mem_range.mpr hk) h
    rw [hP, sub_self]
  let R : ℚ⟦X⟧ := PowerSeries.mk fun m => coeff (m + (n + 1)) (G - P)
  have hG_eq : G = P + X ^ (n + 1) * R := by
    ext k
    by_cases hk : k < n + 1
    · rw [map_add, coeff_X_pow_mul', if_neg (by omega), add_zero]
      have h0 := hdiff k hk
      rw [map_sub] at h0
      linarith
    · rw [map_add, coeff_X_pow_mul', if_pos (by omega)]
      have hP0 : coeff k P = 0 := by
        rw [map_sum]
        refine Finset.sum_eq_zero fun j hj => ?_
        rw [Finset.mem_range] at hj
        simp [coeff_C_mul, coeff_X_pow, show k ≠ j by omega]
      simp [R, hP0, show k - (n + 1) + (n + 1) = k by omega]
  have hsubst : G.subst (X * Q) =
      (∑ k ∈ Finset.range (n + 1), C (coeff k G) * (X * Q) ^ k) +
        (X * Q) ^ (n + 1) * R.subst (X * Q) := by
    conv_lhs => rw [hG_eq]
    rw [← coe_substAlgHom hu, map_add, map_mul, map_pow, substAlgHom_X]
    congr 1
    simp only [P, map_sum, map_mul, map_pow, substAlgHom_X, ← algebraMap_eq, AlgHom.commutes]
  rw [hsubst, add_mul, add_mul, map_add]
  have hrem : coeff n ((X * Q) ^ (n + 1) * R.subst (X * Q) * D (X * Q) * Q⁻¹ ^ (n + 1)) = 0 := by
    rw [mul_pow, mul_assoc, mul_assoc, mul_assoc, coeff_X_pow_mul']
    simp
  rw [hrem, add_zero, Finset.sum_mul, Finset.sum_mul, map_sum]
  rw [Finset.sum_eq_single n]
  · rw [mul_assoc, mul_assoc, coeff_C_mul, ← mul_assoc, lagrange_monomial hQ0 n n, if_pos rfl,
      mul_one]
  · intro k hk hkn
    rw [mul_assoc, mul_assoc, coeff_C_mul, ← mul_assoc, lagrange_monomial hQ0 n k, if_neg hkn,
      mul_zero]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) h

private noncomputable def Q0 : ℚ⟦X⟧ :=
  C (1 / 9 : ℚ) * ∑ j ∈ Finset.range 9, (1 - 3 * X : ℚ⟦X⟧) ^ j

private lemma Q0_mul_eq : 27 * X * Q0 = 1 - (1 - 3 * X : ℚ⟦X⟧) ^ 9 := by
  have hgeom : (3 * X : ℚ⟦X⟧) * ∑ j ∈ Finset.range 9, (1 - 3 * X : ℚ⟦X⟧) ^ j =
      1 - (1 - 3 * X : ℚ⟦X⟧) ^ 9 := by
    have h := mul_geom_sum (1 - 3 * X : ℚ⟦X⟧) 9
    linear_combination -h
  unfold Q0
  have h1 : (27 * X : ℚ⟦X⟧) * (C (1 / 9 : ℚ) * ∑ j ∈ Finset.range 9, (1 - 3 * X : ℚ⟦X⟧) ^ j) =
      (3 * X : ℚ⟦X⟧) * ∑ j ∈ Finset.range 9, (1 - 3 * X : ℚ⟦X⟧) ^ j := by
    have h27 : (27 : ℚ⟦X⟧) * C (1 / 9 : ℚ) = 3 := by
      rw [← map_ofNat C 27, ← map_mul]
      norm_num
      exact map_ofNat C 3
    linear_combination (X * ∑ j ∈ Finset.range 9, (1 - 3 * X : ℚ⟦X⟧) ^ j) * h27
  rw [h1, hgeom]

private lemma Q0_constantCoeff : constantCoeff Q0 = 1 := by
  unfold Q0
  simp [Finset.sum_range_succ]
  norm_num

private lemma D_X_mul_Q0 : D (X * Q0) = (1 - 3 * X : ℚ⟦X⟧) ^ 8 := by
  have h1 : C 27 * (X * Q0) = 1 - (1 - C 3 * X : ℚ⟦X⟧) ^ 9 := by
    simp only [map_ofNat]
    linear_combination Q0_mul_eq
  have h2 := congrArg D h1
  simp only [Derivation.leibniz, derivative_C, smul_eq_mul, map_sub,
    Derivation.map_one_eq_zero, Derivation.leibniz_pow, derivative_X, mul_one, zero_sub,
    mul_neg] at h2
  simp only [map_ofNat] at h2
  have h3 : (27 : ℚ⟦X⟧) * (D (X * Q0) - (1 - 3 * X) ^ 8) = 0 := by
    have hdx : D (X * Q0) = X * D Q0 + Q0 := by simp [Derivation.leibniz]
    rw [hdx]
    linear_combination h2
  have h27ne : (27 : ℚ⟦X⟧) ≠ 0 := ne_of_apply_ne constantCoeff (by simp [map_ofNat])
  exact sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_left h27ne)

private noncomputable def F0 : ℚ⟦X⟧ := Q0⁻¹

private lemma F0_constantCoeff : constantCoeff F0 = 1 := by
  have h := congrArg constantCoeff (PowerSeries.mul_inv_cancel Q0 (by rw [Q0_constantCoeff]; exact one_ne_zero))
  simp only [map_mul, map_one, Q0_constantCoeff, one_mul] at h
  exact h

private lemma F0_isA097191 : IsA097191 F0 := by
  refine ⟨F0_constantCoeff, fun n => ?_⟩
  have hinv27 : (1 - 27 * X : ℚ⟦X⟧) * (1 - 27 * X : ℚ⟦X⟧)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by simp [map_ofNat])
  have hphi0 : constantCoeff (X * Q0) = 0 := by simp
  have hu : HasSubst (X * Q0) := .of_constantCoeff_zero' hphi0
  have h127 : (1 - 27 * X : ℚ⟦X⟧).subst (X * Q0) = (1 - 3 * X : ℚ⟦X⟧) ^ 9 := by
    rw [← coe_substAlgHom hu, map_sub, map_one, map_mul, map_ofNat, substAlgHom_X]
    linear_combination -Q0_mul_eq
  have hGsubst : ((1 - 27 * X : ℚ⟦X⟧)⁻¹).subst (X * Q0) * (1 - 3 * X : ℚ⟦X⟧) ^ 9 = 1 := by
    have h := congrArg (substAlgHom hu) hinv27
    rw [map_mul, map_one, coe_substAlgHom hu, h127] at h
    linear_combination h
  have hprod : ((1 - 27 * X : ℚ⟦X⟧)⁻¹).subst (X * Q0) * D (X * Q0) = (1 - 3 * X : ℚ⟦X⟧)⁻¹ := by
    have h13 : (1 - 3 * X : ℚ⟦X⟧) * (1 - 3 * X : ℚ⟦X⟧)⁻¹ = 1 :=
      PowerSeries.mul_inv_cancel _ (by simp [map_ofNat])
    have hne : (1 - 3 * X : ℚ⟦X⟧) ≠ 0 := ne_of_apply_ne constantCoeff (by simp [map_ofNat])
    apply mul_left_cancel₀ hne
    rw [h13, D_X_mul_Q0]
    linear_combination hGsubst
  have hlag := lagrange_coeff Q0_constantCoeff ((1 - 27 * X : ℚ⟦X⟧)⁻¹) n
  rw [hprod] at hlag
  have hcoeff_inv : ∀ c : ℚ, ∀ m : ℕ, coeff m ((1 - C c * X : ℚ⟦X⟧)⁻¹) = c ^ m := by
    intro c m
    have hmul : (1 - C c * X : ℚ⟦X⟧) * (PowerSeries.mk fun k => c ^ k) = 1 := by
      ext k
      rcases k with _ | k
      · simp
      · rw [sub_mul, one_mul, show C c * X * (PowerSeries.mk fun k => c ^ k) =
          C c * ((PowerSeries.mk fun k => c ^ k) * X) by ring]
        simp [pow_succ, mul_comm]
    have heq : (1 - C c * X : ℚ⟦X⟧)⁻¹ = PowerSeries.mk fun k => c ^ k := by
      have h1 : (1 - C c * X : ℚ⟦X⟧) * (1 - C c * X : ℚ⟦X⟧)⁻¹ = 1 :=
        PowerSeries.mul_inv_cancel _ (by simp)
      have hne : (1 - C c * X : ℚ⟦X⟧) ≠ 0 := ne_of_apply_ne constantCoeff (by simp)
      exact mul_left_cancel₀ hne (h1.trans hmul.symm)
    rw [heq, coeff_mk]
  have h27 : coeff n ((1 - 27 * X : ℚ⟦X⟧)⁻¹) = 27 ^ n := by
    have := hcoeff_inv 27 n
    simpa [map_ofNat] using this
  have h3 : ∀ m : ℕ, coeff m ((1 - 3 * X : ℚ⟦X⟧)⁻¹) = 3 ^ m := by
    intro m
    have := hcoeff_inv 3 m
    simpa [map_ofNat] using this
  rw [h27] at hlag
  have hmul_sum : coeff n ((1 - 3 * X : ℚ⟦X⟧)⁻¹ * F0 ^ (n + 1)) =
      ∑ k ∈ Finset.range (n + 1), coeff k (F0 ^ (n + 1)) * 3 ^ (n - k) := by
    rw [mul_comm, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => coeff i (F0 ^ (n + 1)) * coeff j ((1 - 3 * X : ℚ⟦X⟧)⁻¹)), Nat.succ_eq_add_one]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [h3]
  change coeff n ((1 - 3 * X : ℚ⟦X⟧)⁻¹ * F0 ^ (n + 1)) = 27 ^ n at hlag
  rw [hmul_sum] at hlag
  unfold rowPolyEval
  have h3n : (3 : ℚ) ^ n ≠ 0 := by positivity
  apply mul_left_cancel₀ h3n
  rw [Finset.mul_sum]
  have hterm : ∀ k ∈ Finset.range (n + 1),
      (3 : ℚ) ^ n * (coeff k (F0 ^ (n + 1)) * (1 / 3 : ℚ) ^ k) =
        coeff k (F0 ^ (n + 1)) * (3 : ℚ) ^ (n - k) := by
    intro k hk
    rw [Finset.mem_range] at hk
    have hk_le : k ≤ n := by omega
    rw [one_div, inv_pow, ← mul_assoc, mul_comm ((3 : ℚ) ^ n), mul_assoc]
    congr 1
    have hsplit : (3 : ℚ) ^ n = (3 : ℚ) ^ (n - k) * (3 : ℚ) ^ k := by
      rw [← pow_add, Nat.sub_add_cancel hk_le]
    have h3k : (3 : ℚ) ^ k ≠ 0 := by positivity
    rw [hsplit]
    field_simp
  rw [Finset.sum_congr rfl hterm, hlag]
  rw [show (27 : ℚ) = 3 * 9 by norm_num, mul_pow]

private lemma isA097191_unique {F : ℚ⟦X⟧} (hF : IsA097191 F) : F = F0 := by
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | n
    · rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply,
        hF.1, F0_constantCoeff]
    · have h1 := hF.2 (n + 1)
      have h2 := F0_isA097191.2 (n + 1)
      have hsub : rowPolyEval F (n + 1) (1 / 3 : ℚ) - rowPolyEval F0 (n + 1) (1 / 3 : ℚ) = 0 := by
        linarith
      unfold rowPolyEval at hsub
      rw [Finset.sum_range_succ (f := fun k => coeff k (F ^ (n + 2)) * (1 / 3 : ℚ) ^ k),
        Finset.sum_range_succ (f := fun k => coeff k (F0 ^ (n + 2)) * (1 / 3 : ℚ) ^ k)] at hsub
      have heq_lt : ∑ k ∈ Finset.range (n + 1), coeff k (F ^ (n + 2)) * (1 / 3 : ℚ) ^ k =
          ∑ k ∈ Finset.range (n + 1), coeff k (F0 ^ (n + 2)) * (1 / 3 : ℚ) ^ k := by
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [Finset.mem_range] at hk
        rw [pow_coeff_eq_lt ih (n + 2) k hk]
      rw [heq_lt] at hsub
      have htop : (coeff (n + 1) (F ^ (n + 2)) - coeff (n + 1) (F0 ^ (n + 2))) *
          (1 / 3 : ℚ) ^ (n + 1) = 0 := by
        linear_combination hsub
      have hdiff := pow_coeff_diff (F₁ := F) (F₂ := F0) (n := n + 1) (by omega)
        hF.1 F0_constantCoeff ih (n + 2)
      rw [hdiff] at htop
      have hne1 : ((n + 2 : ℕ) : ℚ) ≠ 0 := by positivity
      have hne2 : (1 / 3 : ℚ) ^ (n + 1) ≠ 0 := by positivity
      have h0 : coeff (n + 1) F - coeff (n + 1) F0 = 0 := by
        have := (mul_eq_zero.mp htop).resolve_right hne2
        exact (mul_eq_zero.mp this).resolve_left hne1
      linarith

private lemma exists_unique_A097191 : ∃! F : ℚ⟦X⟧, IsA097191 F :=
  ⟨F0, F0_isA097191, fun _ hF => isA097191_unique hF⟩

private lemma A097191_rational (F : ℚ⟦X⟧) (hF : IsA097191 F) :
    F * (1 - (1 - 3 * X) ^ 9) = 27 * X := by
  rw [isA097191_unique hF, ← Q0_mul_eq, F0]
  have hQinv : Q0 * Q0⁻¹ = 1 := PowerSeries.mul_inv_cancel Q0 (by rw [Q0_constantCoeff]; exact one_ne_zero)
  calc Q0⁻¹ * (27 * X * Q0) = 27 * X * (Q0 * Q0⁻¹) := by ring
    _ = 27 * X := by rw [hQinv, mul_one]

private lemma A097192_mainDiag_gf_and_rec (F : ℚ⟦X⟧) (hF : IsA097191 F) :
    (PowerSeries.mk (mainDiag F)) ^ 9 * (1 - 27 * X) ^ 8 = 1 ∧
    ∀ n : ℕ, 1 ≤ n →
      (n : ℚ) * mainDiag F n + 3 * (1 - 9 * (n : ℚ)) * mainDiag F (n - 1) = 0 := by
  rw [isA097191_unique hF]
  let G : ℚ⟦X⟧ := (PowerSeries.binomialSeries ℚ (-8 / 9 : ℚ)).subst (-27 * X)
  have hu27 : HasSubst (-27 * X : ℚ⟦X⟧) := .of_constantCoeff_zero' (by simp)
  have hG0 : constantCoeff G = 1 := by
    have h0 : (-27 * X : ℚ⟦X⟧).constantCoeff = 0 := by simp
    have hf : (PowerSeries.binomialSeries ℚ (-8 / 9 : ℚ) - 1).constantCoeff = 0 := by
      simp [PowerSeries.binomialSeries]
    have hs := PowerSeries.constantCoeff_subst_eq_zero h0
      (PowerSeries.binomialSeries ℚ (-8 / 9 : ℚ) - 1) hf
    rw [← coe_substAlgHom hu27, map_sub, map_one, coe_substAlgHom hu27] at hs
    simp only [map_sub, map_one] at hs
    change constantCoeff G - 1 = 0 at hs
    linarith
  have hG9 : G ^ 9 * (1 - 27 * X) ^ 8 = 1 := by
    have hpow : (PowerSeries.binomialSeries ℚ (-8 / 9 : ℚ)) ^ 9 * (1 + X) ^ 8 = 1 := by
      have h9 : (PowerSeries.binomialSeries ℚ (-8 / 9 : ℚ)) ^ 9 =
          PowerSeries.binomialSeries ℚ (-8 : ℚ) := by
        have hstep : ∀ k : ℕ, (PowerSeries.binomialSeries ℚ (-8 / 9 : ℚ)) ^ k =
            PowerSeries.binomialSeries ℚ ((k : ℚ) * (-8 / 9 : ℚ)) := by
          intro k
          induction k with
          | zero => simp [PowerSeries.binomialSeries_zero]
          | succ k ih =>
            rw [pow_succ, ih, ← PowerSeries.binomialSeries_add]
            congr 1
            push_cast
            ring
        simpa [show (9 : ℚ) * (-8 / 9 : ℚ) = -8 by norm_num] using hstep 9
      have h8 : (1 + X : ℚ⟦X⟧) ^ 8 = PowerSeries.binomialSeries ℚ (8 : ℚ) := by
        rw [show (8 : ℚ) = ((8 : ℕ) : ℚ) by norm_num, PowerSeries.binomialSeries_nat]
      rw [h9, h8, ← PowerSeries.binomialSeries_add]
      norm_num
    have hs := congrArg (substAlgHom hu27) hpow
    rw [map_mul, map_pow, map_pow, map_add, map_one, substAlgHom_X, coe_substAlgHom hu27] at hs
    have h1 : (1 + (-27 * X) : ℚ⟦X⟧) = 1 - 27 * X := by ring
    rw [h1] at hs
    exact hs
  have hphi0 : constantCoeff (X * Q0) = 0 := by simp
  have hu : HasSubst (X * Q0) := .of_constantCoeff_zero' hphi0
  have h127 : (1 - 27 * X : ℚ⟦X⟧).subst (X * Q0) = (1 - 3 * X : ℚ⟦X⟧) ^ 9 := by
    rw [← coe_substAlgHom hu, map_sub, map_one, map_mul, map_ofNat, substAlgHom_X]
    linear_combination -Q0_mul_eq
  have hGsubst_mul : G.subst (X * Q0) * D (X * Q0) = 1 := by
    have h9 := congrArg (substAlgHom hu) hG9
    rw [map_mul, map_pow, map_pow, map_one, coe_substAlgHom hu, h127] at h9
    have hpow9 : (G.subst (X * Q0) * (1 - 3 * X : ℚ⟦X⟧) ^ 8) ^ 9 = 1 := by
      rw [mul_pow, ← pow_mul, show 8 * 9 = 9 * 8 by norm_num, pow_mul]
      exact h9
    have h0sub : constantCoeff (G.subst (X * Q0)) = 1 := by
      have hf : (G - 1).constantCoeff = 0 := by simp [hG0]
      have hs := PowerSeries.constantCoeff_subst_eq_zero hphi0 (G - 1) hf
      rw [← coe_substAlgHom hu, map_sub, map_one, coe_substAlgHom hu] at hs
      simp only [map_sub, map_one] at hs
      change constantCoeff (G.subst (X * Q0)) - 1 = 0 at hs
      linarith
    have h0prod : constantCoeff (G.subst (X * Q0) * (1 - 3 * X : ℚ⟦X⟧) ^ 8) = 1 := by
      simp [map_mul, map_pow, h0sub]
    rw [D_X_mul_Q0]
    exact eq_one_of_pow_nine h0prod hpow9
  have hdiag_eq : PowerSeries.mk (mainDiag F0) = G := by
    ext n
    rw [coeff_mk, mainDiag]
    have hlag := lagrange_coeff Q0_constantCoeff G n
    rw [hGsubst_mul, one_mul] at hlag
    exact hlag
  rw [hdiag_eq]
  refine ⟨hG9, fun n hn => ?_⟩
  have hrec := parent_rec G (by rw [coeff_zero_eq_constantCoeff_apply, hG0]) hG9 n hn
  have hm1 : mainDiag F0 n = coeff n G := by rw [← hdiag_eq, coeff_mk]
  have hm2 : mainDiag F0 (n - 1) = coeff (n - 1) G := by rw [← hdiag_eq, coeff_mk]
  rw [hm1, hm2]
  linear_combination hrec

end A097192C2

theorem OMA.solution : type_of% @OMA.S_oeis_a097192_c2.main :=
  ⟨A097192C2.parent_rec, A097192C2.exists_unique_A097191,
   A097192C2.A097191_rational, A097192C2.A097192_mainDiag_gf_and_rec⟩
