import OMAStatements.S_oeis_a270661_c2
import Mathlib

namespace OMA.A270661C2

open OMA.S_oeis_a270661_c2 PowerSeries

/-- The series 1/(1-X). -/
noncomputable abbrev U : ℚ⟦X⟧ := mk 1

lemma U_mul : (1 - X) * U = 1 := by rw [mul_comm]; exact mk_one_mul_one_sub_eq_one ℚ

lemma trunc_decomp (f : ℚ⟦X⟧) (N : ℕ) :
    ∃ ρ : ℚ⟦X⟧, f = (∑ k ∈ Finset.range N, coeff k f • (X : ℚ⟦X⟧) ^ k) + X ^ N * ρ := by
  have : (X : ℚ⟦X⟧) ^ N ∣ f - ∑ k ∈ Finset.range N, coeff k f • (X : ℚ⟦X⟧) ^ k := by
    rw [X_pow_dvd_iff]
    intro m hm
    simp [map_sum, coeff_X_pow, hm]
  obtain ⟨ρ, hρ⟩ := this
  exact ⟨ρ, by rw [← hρ]; ring⟩

lemma coeff_zero_of_dvd {n : ℕ} {f : ℚ⟦X⟧} (h : (X : ℚ⟦X⟧) ^ (n + 1) ∣ f) : coeff n f = 0 :=
  X_pow_dvd_iff.mp h n (by omega)

/-- The Catalan generating function over the rationals. -/
noncomputable def K : ℚ⟦X⟧ := mk fun n => (catalan n : ℚ)

lemma K_eq : K = 1 + X * K ^ 2 := by
  have h := congrArg (PowerSeries.map (Nat.castRingHom ℚ)) catalanSeries_sq_mul_X_add_one
  have hK : PowerSeries.map (Nat.castRingHom ℚ) catalanSeries = K := by
    ext n; simp [K, catalanSeries]
  simp only [map_add, map_mul, map_pow, map_X, map_one, hK] at h
  conv_lhs => rw [← h]
  ring

/-- The inner variable u = x(1+x)/(1-x). -/
noncomputable def u : ℚ⟦X⟧ := X * (1 + X) * U

lemma u_c0 : constantCoeff u = 0 := by simp [u]

lemma hsu : HasSubst u := HasSubst.of_constantCoeff_zero' u_c0

/-- The Catalan series evaluated at u. -/
noncomputable def T : ℚ⟦X⟧ := substAlgHom hsu K

lemma T_eq : T = 1 + u * T ^ 2 := by
  have h : substAlgHom hsu K = substAlgHom hsu (1 + X * K ^ 2) := by rw [← K_eq]
  simp only [map_add, map_one, map_mul, map_pow, substAlgHom_X] at h
  exact h

lemma S_sq : S ^ 2 = R := by
  rw [S, sq, ← coe_substAlgHom (.of_constantCoeff_zero' (by simp [R])),
    ← map_mul, ← binomialSeries_add, show (1 / 2 + 1 / 2 : ℚ) = (1 : ℕ) by norm_num,
    binomialSeries_nat, pow_one, map_add, map_one, substAlgHom_X]
  ring

lemma S_c0 : constantCoeff S = 1 := by
  have hf : constantCoeff (R - 1) = 0 := by simp [R]
  have hs : HasSubst (R - 1) := HasSubst.of_constantCoeff_zero' hf
  have h : PowerSeries.binomialSeries ℚ (1 / 2 : ℚ)
      = 1 + (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ) - 1) := by ring
  rw [S, h, subst_add hs]
  have h1 : (1 : PowerSeries ℚ).subst (R - 1) = 1 := by
    rw [← map_one (C (R := ℚ)), subst_C]; rfl
  rw [h1, map_add, map_one]
  have h2 := constantCoeff_subst_eq_zero (a := R - 1) hf
    (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ) - 1) (by simp)
  have : constantCoeff ((PowerSeries.binomialSeries ℚ (1 / 2 : ℚ) - 1).subst (R - 1)) = 0 := h2
  rw [this, add_zero]

lemma S_eq : S = (1 - X) * (1 - 2 * u * T) := by
  set Q : ℚ⟦X⟧ := (1 - X) * (1 - 2 * u * T) with hQ
  have hQ2 : Q ^ 2 = R := by
    rw [hQ, R, u]
    have h1 := T_eq
    have h2 := U_mul
    rw [u] at h1
    linear_combination (-4 * U * X ^ 4 + 4 * U * X ^ 3 + 4 * U * X ^ 2 - 4 * U * X) * h1
      + (4 * X ^ 3 - 4 * X) * h2
  have hQ0 : constantCoeff Q = 1 := by simp [hQ, u_c0]
  have hprod : (S - Q) * (S + Q) = 0 := by linear_combination S_sq - hQ2
  have hne : S + Q ≠ 0 := by
    intro h
    have := congrArg constantCoeff h
    rw [map_add, S_c0, hQ0] at this
    norm_num at this
  exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right hne)

lemma dU : d⁄dX ℚ U = U ^ 2 := by
  have h := congrArg (d⁄dX ℚ) U_mul
  simp only [Derivation.leibniz, map_sub, Derivation.map_one_eq_zero, derivative_X,
    smul_eq_mul] at h
  have h2 := U_mul
  linear_combination U * h - (d⁄dX ℚ U) * h2

lemma du : d⁄dX ℚ u = (1 + 2 * X) * U + X * (1 + X) * U ^ 2 := by
  simp only [u, Derivation.leibniz, map_add, Derivation.map_one_eq_zero, derivative_X,
    smul_eq_mul, dU]
  ring

/-- The generating function series of the former edition. -/
noncomputable def G : ℚ⟦X⟧ :=
  (1 + X - 3 * X ^ 2 + X ^ 3 + (-1 - 2 * X + X ^ 2) * S)
      * (2 - 2 * X - 2 * X ^ 2 + 2 * X ^ 3 : PowerSeries ℚ)⁻¹

lemma G_eq : G = X * (T * d⁄dX ℚ u) := by
  symm
  rw [G, PowerSeries.eq_mul_inv_iff_mul_eq (by simp [← map_ofNat C]), du, S_eq, u]
  linear_combination (-2 * T * U * X ^ 2 * (X - 1) * (X + 1) ^ 2) * U_mul

lemma X_dvd_u : (X : ℚ⟦X⟧) ∣ u := ⟨(1 + X) * U, by rw [u]; ring⟩

lemma coeff_TU (n : ℕ) : coeff n (T * d⁄dX ℚ u)
    = ∑ k ∈ Finset.range (n + 1), (catalan k : ℚ) * coeff n (u ^ k * d⁄dX ℚ u) := by
  obtain ⟨ρ, hρ⟩ := trunc_decomp K (n + 1)
  have hT : T = ∑ k ∈ Finset.range (n + 1), coeff k K • u ^ k + u ^ (n + 1) * substAlgHom hsu ρ := by
    have h := congrArg (substAlgHom hsu) hρ
    simp only [map_add, map_sum, map_smul, map_mul, map_pow, substAlgHom_X] at h
    exact h
  have htail : coeff n (u ^ (n + 1) * substAlgHom hsu ρ * d⁄dX ℚ u) = 0 := by
    apply coeff_zero_of_dvd
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd X_dvd_u _) _) _
  rw [hT, add_mul, Finset.sum_mul, map_add, map_sum, htail, add_zero]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_mul_assoc, LinearMap.map_smul, smul_eq_mul]
  simp [K]

lemma coeff_uk (n k : ℕ) : coeff n (u ^ k * d⁄dX ℚ u) * ((k : ℚ) + 1)
    = coeff (n + 1) (u ^ (k + 1)) * ((n : ℚ) + 1) := by
  rw [← coeff_derivative, Derivation.leibniz_pow, Nat.add_sub_cancel, smul_eq_mul,
    ← Nat.cast_smul_eq_nsmul ℚ, LinearMap.map_smul, smul_eq_mul]
  push_cast
  ring

lemma coeff_oneAddX_pow (m j : ℕ) : coeff j ((1 + X : ℚ⟦X⟧) ^ m) = (m.choose j : ℚ) := by
  have : ((1 + X : ℚ⟦X⟧)) ^ m = (((1 + Polynomial.X) ^ m : Polynomial ℚ) : ℚ⟦X⟧) := by
    simp
  rw [this, Polynomial.coeff_coe, Polynomial.coeff_one_add_X_pow]

lemma coeff_uk1 (n k : ℕ) (hk : k ≤ n) : coeff (n + 1) (u ^ (k + 1))
    = ∑ i ∈ Finset.range (n - k + 1),
        ((Nat.choose (k + 1) (n - k - i) : ℚ) * (Nat.choose (k + i) k : ℚ)) := by
  have h : u ^ (k + 1) = X ^ (k + 1) * ((1 + X) ^ (k + 1) * U ^ (k + 1)) := by
    rw [u, mul_pow, mul_pow]; ring
  rw [h, coeff_X_pow_mul', if_pos (by omega), show n + 1 - (k + 1) = n - k by omega,
    mk_one_pow_eq_mk_choose_add, coeff_mul]
  simp only [coeff_oneAddX_pow, coeff_mk]
  rw [← Finset.Nat.sum_antidiagonal_swap]
  simp only [Prod.fst_swap, Prod.snd_swap]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => ((Nat.choose (k + 1) j : ℚ) * (Nat.choose (k + i) k : ℚ)))]

lemma A_eq_a (n : ℕ) : A270661 n = a n := by
  have ha : a n = coeff (n + 1) G := rfl
  rw [ha, G_eq, coeff_succ_X_mul, coeff_TU, A270661, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ n := by simpa [Finset.mem_range, Nat.lt_succ_iff] using hk
  have h1 := coeff_uk n k
  rw [coeff_uk1 n k hk'] at h1
  have hc : ((k : ℚ) + 1) * (catalan k : ℚ) = (Nat.choose (2 * k) k : ℚ) := by
    rw [← Nat.centralBinom_eq_two_mul_choose, ← succ_mul_catalan_eq_centralBinom]
    push_cast; ring
  rw [← hc]
  have hk1 : ((k : ℚ) + 1) ≠ 0 := by positivity
  field_simp
  linear_combination (-(catalan k : ℚ)) * h1

/-- The first-order equation of the former edition's proof (square-root elimination), for `G`. -/
lemma key :
    (4 * X - 16 * X ^ 2 - 52 * X ^ 3 + 64 * X ^ 4 + 76 * X ^ 5 - 64 * X ^ 6 - 28 * X ^ 7
        + 16 * X ^ 8) * d⁄dX ℚ G + (80 * X ^ 2 - 8 * X ^ 3 - 48 * X ^ 4 - 16 * X ^ 5
        - 8 * X ^ 7) * G =
      4 * X + 24 * X ^ 2 + 36 * X ^ 3 - 16 * X ^ 4 - 36 * X ^ 5 + 24 * X ^ 6 - 4 * X ^ 7 := by
  have hS := S_sq
  unfold R at hS
  have hd : G = (1 + X - 3 * X ^ 2 + X ^ 3 + (-1 - 2 * X + X ^ 2) * S)
      * (2 - 2 * X - 2 * X ^ 2 + 2 * X ^ 3 : PowerSeries ℚ)⁻¹ := rfl
  have hG := (PowerSeries.eq_mul_inv_iff_mul_eq (by simp [← map_ofNat C])).1 hd
  have h1 := congrArg (d⁄dX ℚ) hS
  have h2 := congrArg (d⁄dX ℚ) hG
  simp [← map_ofNat C] at h1 h2
  simp only [map_ofNat] at h1 h2
  refine mul_left_cancel₀ (a := (1 - X : ℚ⟦X⟧))
    (ne_of_apply_ne constantCoeff (by simp)) ?_
  linear_combination -X * ((-2 + 8 * X + 24 * X ^ 2 - 24 * X ^ 3 - 14 * X ^ 4
    + 8 * X ^ 5) * h2 - (2 + 38 * X - 50 * X ^ 2 - 34 * X ^ 3 + 28 * X ^ 4) * hG + (-1
    - 2 * X + X ^ 2) ^ 2 * (S * h1 - 2 * d⁄dX ℚ S * hS))

/-- A third-order linear differential equation for `G`, obtained from `key` and its first two
derivatives. -/
lemma ode3 :
    (X ^ 3 - 6 * X ^ 4 + 10 * X ^ 6 - X ^ 7 - 4 * X ^ 8) * d⁄dX ℚ (d⁄dX ℚ (d⁄dX ℚ G))
      + (-4 * X ^ 2 + 14 * X ^ 3 + 2 * X ^ 4 + 28 * X ^ 5 - 10 * X ^ 6 - 30 * X ^ 7)
        * d⁄dX ℚ (d⁄dX ℚ G)
      + (3 * X - 2 * X ^ 2 + 8 * X ^ 3 - 42 * X ^ 4 - 23 * X ^ 5 - 24 * X ^ 6) * d⁄dX ℚ G
      + (-20 * X ^ 2 + 6 * X ^ 3 + 12 * X ^ 4 + 6 * X ^ 5) * G
      = 3 * X - 12 * X ^ 2 - 18 * X ^ 3 + 12 * X ^ 4 + 3 * X ^ 5 := by
  have k0 := key
  have k1 := congrArg (d⁄dX ℚ) key
  simp [← map_ofNat C] at k1
  simp only [map_ofNat] at k1
  have k2 := congrArg (d⁄dX ℚ) k1
  simp [← map_ofNat C] at k2
  simp only [map_ofNat] at k2
  refine mul_left_cancel₀ (a := (4 + 16 * X + 8 * X ^ 2 - 16 * X ^ 3 + 4 * X ^ 4 : ℚ⟦X⟧))
    (ne_of_apply_ne constantCoeff (by simp [← map_ofNat C])) ?_
  linear_combination (9 + 20 * X - 17 * X ^ 2) * k0 + (-6 * X - 14 * X ^ 2 + 8 * X ^ 3) * k1
    + (X ^ 2 + 2 * X ^ 3 - X ^ 4) * k2

/-- The second recurrence of the site text, for the generating-function sequence `a`. -/
lemma rec2_a : ∀ n : ℕ, 5 ≤ n →
      ((n : ℚ) + 1) * ((n : ℚ) ^ 2 - 5 * (n : ℚ) + 3) * a n
        - 2 * (n : ℚ) * (3 * (n : ℚ) ^ 2 - 16 * (n : ℚ) + 14) * a (n - 1)
        + 2 * ((n : ℚ) + 4) * ((n : ℚ) - 3) * a (n - 2)
        + 2 * (5 * (n : ℚ) ^ 3 - 31 * (n : ℚ) ^ 2 + 39 * (n : ℚ) + 9) * a (n - 3)
        + (-(n : ℚ) ^ 3 + 2 * (n : ℚ) ^ 2 + 21) * a (n - 4)
        - 2 * (2 * (n : ℚ) - 9) * ((n : ℚ) ^ 2 - 3 * (n : ℚ) - 1) * a (n - 5) = 0 := by
  intro n hn
  obtain ⟨m, rfl⟩ := le_iff_exists_add'.1 hn
  have ha : ∀ j, a j = coeff (j + 1) G := fun j => rfl
  simp only [ha]
  have h := congrArg (coeff (m + 6)) ode3
  rcases m with _ | _ | m <;>
  simp [← map_ofNat C, add_mul, sub_mul, mul_assoc, coeff_C_mul,
    coeff_derivative, coeff_X_pow_mul', add_assoc] at h ⊢ <;>
  linear_combination h

-- The former edition's proof from upstream main (proofs/oeis-a270661.lean), copied unchanged
-- apart from the statement line.
/-- (i) The former edition's recurrence for `a`. -/
lemma parent_main : ∀ n : ℕ, 7 ≤ n →
    ((n : ℚ) + 1) * a n + (-4 * (n : ℚ)) * a (n - 1) + (-13 * (n : ℚ) + 33) * a (n - 2)
      + (16 * (n : ℚ) - 34) * a (n - 3) + (19 * (n : ℚ) - 69) * a (n - 4)
      + (-16 * (n : ℚ) + 60) * a (n - 5) + (-7 * (n : ℚ) + 35) * a (n - 6)
      + (4 * (n : ℚ) - 26) * a (n - 7) = 0 := by
  intro n hn
  obtain ⟨m, rfl⟩ := le_iff_exists_add'.1 hn
  -- Prove the square identity in the substitution algebra, for the whole radicand.
  have hS : S ^ 2 = R := by
    rw [S, sq, ← coe_substAlgHom (.of_constantCoeff_zero' (by simp [R])),
      ← map_mul, ← binomialSeries_add, show (1 / 2 + 1 / 2 : ℚ) = (1 : ℕ) by norm_num,
      binomialSeries_nat, pow_one, map_add, map_one, substAlgHom_X]
    ring
  unfold R at hS
  unfold a
  generalize hd : (_ * _⁻¹ : ℚ⟦X⟧) = G
  have hG := (PowerSeries.eq_mul_inv_iff_mul_eq (by simp [← map_ofNat C])).1 hd.symm
  have h1 := congrArg (d⁄dX ℚ) hS
  have h2 := congrArg (d⁄dX ℚ) hG
  simp [← map_ofNat C] at h1 h2
  simp only [map_ofNat] at h1 h2
  -- Eliminate the square root and its derivative before extracting coefficients.
  have key :
      (4 * X - 16 * X ^ 2 - 52 * X ^ 3 + 64 * X ^ 4 + 76 * X ^ 5 - 64 * X ^ 6 - 28 * X ^ 7
        + 16 * X ^ 8) * d⁄dX ℚ G + (80 * X ^ 2 - 8 * X ^ 3 - 48 * X ^ 4 - 16 * X ^ 5
        - 8 * X ^ 7) * G =
      4 * X + 24 * X ^ 2 + 36 * X ^ 3 - 16 * X ^ 4 - 36 * X ^ 5 + 24 * X ^ 6 - 4 * X ^ 7 := by
    refine mul_left_cancel₀ (a := (1 - X : ℚ⟦X⟧))
      (ne_of_apply_ne constantCoeff (by simp)) ?_
    linear_combination -X * ((-2 + 8 * X + 24 * X ^ 2 - 24 * X ^ 3 - 14 * X ^ 4
      + 8 * X ^ 5) * h2 - (2 + 38 * X - 50 * X ^ 2 - 34 * X ^ 3 + 28 * X ^ 4) * hG + (-1
      - 2 * X + X ^ 2) ^ 2 * (S * h1 - 2 * d⁄dX ℚ S * hS))
  have h := congrArg (coeff (m+8)) key
  simp [← map_ofNat C, add_mul, sub_mul, mul_assoc, coeff_C_mul,
    coeff_derivative, coeff_X_pow_mul', add_assoc] at h ⊢
  linear_combination h/4

end OMA.A270661C2

open OMA.A270661C2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a270661_c2.main :=
  ⟨parent_main, A_eq_a,
    fun n hn => by simp only [A_eq_a]; linear_combination parent_main n hn,
    fun n hn => by simp only [A_eq_a]; exact rec2_a n hn⟩
