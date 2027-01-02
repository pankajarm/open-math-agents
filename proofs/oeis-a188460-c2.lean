import OMAStatements.S_oeis_a188460_c2
import Mathlib

/-! Proof of oeis-a188460-c2. Part (i) is the proof on upstream main (shortened in batch PR #292501 by
@mikkolaaks0; the site credits the solution to @marcusbuffett, PR #72262), copied with its
attribution comments and renamed namespaces. Part (ii) computes the generating function of the
diagonal sums of A119308 through the Catalan series and the binomial series, and identifies it
with the g.f. of the entry; part (iii) combines (i) and (ii). -/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c73ac2880df97f53198524ada47b44565d33a98e/proofs/oeis-a188460.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c73ac2880df97f53198524ada47b44565d33a98e/proofs/oeis-a026031.lean (via LTS Wiki)
-- The logarithmic derivative identity avoids division by S or V.

namespace DiagA188460

open PowerSeries OMA.S_oeis_a188460_c2

noncomputable abbrev D := d⁄dX ℚ

lemma ode (S V T : ℚ⟦X⟧) (q : T = V * S) :
    2 * S ^ 2 * V * D T = (2 * S ^ 2 * D V + V * D (S ^ 2)) * T := by
  rw [q]; simp; ring

theorem part_i : ∀ n : ℕ, 4 ≤ n →
    ((n : ℚ) ^ 2 + 6 * (n : ℚ) + 5) * a n + (-2 * (n : ℚ) ^ 2 - 9 * (n : ℚ) - 10) * a (n - 1)
      + (-(n : ℚ) ^ 2 - 3 * (n : ℚ) - 2) * a (n - 2)
      + (-2 * (n : ℚ) ^ 2 - 3 * (n : ℚ) - 1) * a (n - 3) + ((n : ℚ) ^ 2 - 4) * a (n - 4) = 0 := by
  have u : HasSubst (R - 1) := .of_constantCoeff_zero' (by simp [R])
  have s : S ^ 2 = R := by
    rw [S, ← coe_substAlgHom u, ← map_pow, sq, ← binomialSeries_add,
      show (1 / 2 : ℚ) + 1 / 2 = (1 : ℕ) by norm_num,
      binomialSeries_nat, pow_one, map_add, map_one, substAlgHom_X]
    ring
  intro n hn
  obtain ⟨k, rfl⟩ := le_iff_exists_add'.1 hn
  unfold a
  generalize e : (_ * _⁻¹ : ℚ⟦X⟧) = A
  -- The coefficient of this differential equation gives the recurrence.
  have q :
      C 4 * D (D A) * X - C 8 * D (D A) * X ^ 2 - C 4 * D (D A) * X ^ 3 - C 8 * D (D A) * X ^ 4
        + C 4 * D (D A) * X ^ 5 - C 12 * D A + C 20 * D A * X + C 8 * D A * X ^ 2
        + C 12 * D A * X ^ 3 - C 4 * D A * X ^ 4 - C 24 * A - C 8 * A * X - C 12 * A * X ^ 2
        - C 12 * A * X ^ 3 =
      C 20 * X ^ 4 + C 12 * X ^ 5 := by
    refine mul_left_cancel₀ (a := (-1 + X : ℚ⟦X⟧))
      (ne_of_apply_ne constantCoeff (by simp)) ?_
    have h := ode S (-1 + X)
      (A * (2) - (1 - 2 * X - X ^ 3))
      (by rw [← e, mul_assoc, PowerSeries.inv_mul_cancel]; ring; simp [map_ofNat])
    -- Differentiate the identity before expanding its polynomial coefficients.
    have h2 := congrArg D h
    -- Differentiate numerals as constant series before normalizing the coefficients.
    simp [s, R, ← map_ofNat C] at h h2
    simp only [map_ofNat] at h h2 ⊢
    linear_combination (X) * h2 + (-3) * h
  have c := congrArg (coeff (k + 8)) q
  simp [coeff_mul_X_pow', coeff_derivative] at c ⊢
  linear_combination 1 / 4 * c

noncomputable abbrev U : ℚ⟦X⟧ := mk 1

lemma U_mul : (1 - X) * U = 1 := by rw [mul_comm]; exact mk_one_mul_one_sub_eq_one ℚ

lemma coeff_F (j m : ℕ) : coeff m ((X : ℚ⟦X⟧) ^ j * U ^ (j + 1)) = (m.choose j : ℚ) := by
  rw [mk_one_pow_eq_mk_choose_add, coeff_X_pow_mul']
  split_ifs with h
  · rw [coeff_mk]; congr 2; omega
  · rw [not_le] at h; simp [Nat.choose_eq_zero_of_lt h]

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

noncomputable def w : ℚ⟦X⟧ := X ^ 2 * U

lemma hw : HasSubst w := HasSubst.of_constantCoeff_zero' (by simp [w])

noncomputable def σ : ℚ⟦X⟧ →ₐ[ℚ] ℚ⟦X⟧ := substAlgHom hw

lemma σX : σ X = w := by simp [σ, substAlgHom_X]

lemma σU : (1 - w) * σ U = 1 := by
  have := congrArg σ U_mul
  simpa [σX] using this

noncomputable def phi (i : ℕ) : ℚ⟦X⟧ := mk fun k => (((k + i + 1).choose (2 * i) : ℕ) : ℚ)

lemma phi_zero : phi 0 = U := by ext k; simp [phi]

lemma phi_succ (m : ℕ) : phi (m + 1) = X ^ m * U ^ (2 * m + 2 + 1) := by
  ext k
  rw [phi, coeff_mk, mk_one_pow_eq_mk_choose_add, coeff_X_pow_mul']
  split_ifs with h
  · rw [coeff_mk]; congr 2; omega
  · rw [not_le] at h
    rw [Nat.choose_eq_zero_of_lt (by omega)]; simp

def e (n i : ℕ) : ℕ := ∑ k ∈ Finset.range (n + 1), (k + i + 1).choose (2 * i) * (n - k).choose (k + i)

noncomputable def E (i : ℕ) : ℚ⟦X⟧ := mk fun n => (e n i : ℚ)

lemma E_eq (i : ℕ) : E i = X ^ i * U ^ (i + 1) * σ (phi i) := by
  ext n
  obtain ⟨ρ, hρ⟩ := trunc_decomp (phi i) (n + 1)
  have hsplit : (X : ℚ⟦X⟧) ^ i * U ^ (i + 1) * σ (phi i) =
      (∑ k ∈ Finset.range (n + 1), coeff k (phi i) • (X ^ k * (X ^ (k + i) * U ^ (k + i + 1))))
        + X ^ (n + 1) * (X ^ (n + 1 + i) * U ^ (n + 1 + i + 1) * σ ρ) := by
    conv_lhs => rw [hρ]
    simp only [map_add, map_sum, map_smul, map_mul, map_pow, σX, w]
    rw [mul_add, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_smul_comm]; congr 1; ring
    · ring
  rw [hsplit, map_add, coeff_zero_of_dvd (dvd_mul_right _ _), add_zero, map_sum, E, coeff_mk, e]
  push_cast
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  rw [map_smul, coeff_X_pow_mul', if_pos (by omega), coeff_F, phi, coeff_mk, smul_eq_mul]

noncomputable def B : ℚ⟦X⟧ := 1 - X - X ^ 2

lemma B_eq : B = (1 - X) * (1 - w) := by
  have := U_mul
  simp only [B, w]; linear_combination ((X : ℚ⟦X⟧) ^ 2) * this

noncomputable def Binv : ℚ⟦X⟧ := U * σ U

lemma B_Binv : B * Binv = 1 := by
  rw [B_eq, Binv]; linear_combination (σ U * (1 - w)) * U_mul + σU

lemma B_E0 : B * E 0 = 1 := by
  rw [E_eq, phi_zero, B_eq]; linear_combination (σ U * (1 - w)) * U_mul + σU

noncomputable def z : ℚ⟦X⟧ := X ^ 3 * Binv ^ 2

lemma E_succ (m : ℕ) : (1 - X) * z ^ (m + 1) = X ^ 2 * B * E (m + 1) := by
  rw [E_eq, phi_succ, B_eq, z, Binv]
  simp only [map_mul, map_pow, σX]
  have h1 := U_mul
  have h2 := σU
  simp only [w] at h2 ⊢
  linear_combination ((1 - X) * (X : ℚ⟦X⟧) ^ (3 * m + 3) * U ^ (2 * m + 2) * σ U ^ (2 * m + 2)) * (-h2) + 0 * h1


noncomputable def K : ℚ⟦X⟧ := mk fun n => (catalan n : ℚ)

lemma K_eq : K = 1 + X * K ^ 2 := by
  have h := congrArg (PowerSeries.map (Nat.castRingHom ℚ)) catalanSeries_sq_mul_X_add_one
  have hK : PowerSeries.map (Nat.castRingHom ℚ) catalanSeries = K := by
    ext n; simp [K, catalanSeries]
  simp only [map_add, map_mul, map_pow, map_X, map_one, hK] at h
  conv_lhs => rw [← h]
  ring

lemma hz : HasSubst z := HasSubst.of_constantCoeff_zero' (by simp [z])

noncomputable def τ : ℚ⟦X⟧ →ₐ[ℚ] ℚ⟦X⟧ := substAlgHom hz

lemma τX : τ X = z := by simp [τ, substAlgHom_X]

noncomputable def Y : ℚ⟦X⟧ := τ K

lemma Y_eq : Y = 1 + z * Y ^ 2 := by
  have := congrArg τ K_eq
  simpa [Y, τX] using this

noncomputable def YN (N : ℕ) : ℚ⟦X⟧ := ∑ i ∈ Finset.range N, (catalan i : ℚ) • z ^ i

noncomputable def GN (N : ℕ) : ℚ⟦X⟧ := ∑ i ∈ Finset.range N, (catalan i : ℚ) • E i

lemma YN_GN (m : ℕ) : (1 - X) * YN (m + 1) = B * (1 + X ^ 2 * GN (m + 1)) := by
  induction m with
  | zero =>
    simp only [YN, GN, zero_add, Finset.sum_range_one, catalan_zero, Nat.cast_one, one_smul, pow_zero]
    have := B_E0
    simp only [B] at this ⊢
    linear_combination (-(X : ℚ⟦X⟧) ^ 2) * this
  | succ m ih =>
    rw [YN, Finset.sum_range_succ, ← YN, GN, Finset.sum_range_succ, ← GN]
    have := E_succ m
    simp only [smul_eq_C_mul] at ih ⊢
    linear_combination ih + C (catalan (m + 1) : ℚ) * this

lemma z_pow_dvd (N : ℕ) : (X : ℚ⟦X⟧) ^ N ∣ z ^ N :=
  ⟨Binv ^ (2 * N) * X ^ (2 * N), by rw [z]; ring⟩

lemma Y_sub_YN (N : ℕ) : (X : ℚ⟦X⟧) ^ N ∣ Y - YN N := by
  obtain ⟨ρ, hρ⟩ := trunc_decomp K N
  have : Y = YN N + z ^ N * τ ρ := by
    rw [Y, hρ]
    simp only [map_add, map_sum, map_smul, map_mul, map_pow, τX, YN]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [K]
  rw [this, add_sub_cancel_left]
  exact Dvd.dvd.mul_right (z_pow_dvd N) _

lemma coeff_E_of_lt {m i : ℕ} (h : m < i) : coeff m (E i) = 0 := by
  rw [E, coeff_mk, e, Nat.cast_eq_zero]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [Nat.choose_eq_zero_of_lt (by omega : m - k < k + i), mul_zero]

lemma T_eq (m k M : ℕ) (hM : m + 1 ≤ M) :
    T m k = ∑ i ∈ Finset.range M, m.choose (k + i) * ((k + i + 1).choose (2 * i) * catalan i) := by
  set g : ℕ → ℕ := fun j =>
    m.choose j * (if k ≤ j then (j + 1).choose (2 * (j - k)) * catalan (j - k) else 0) with hg
  have h1 : T m k = ∑ j ∈ Finset.range (k + M), g j := by
    refine Finset.sum_subset (fun j hj => by simp at hj ⊢; omega) fun j _ hj => ?_
    simp only [Finset.mem_range] at hj
    simp [Nat.choose_eq_zero_of_lt (by omega : m < j)]
  rw [h1, ← Finset.sum_range_add_sum_Ico _ (by omega : k ≤ k + M)]
  have h2 : ∑ j ∈ Finset.range k, g j = 0 :=
    Finset.sum_eq_zero fun j hj => by simp at hj; simp [hg]; omega
  rw [h2, zero_add, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [hg]

lemma diag_eq (n : ℕ) : diag n = ∑ i ∈ Finset.range (n + 1), catalan i * e n i := by
  rw [diag]
  rw [Finset.sum_congr rfl fun k _ => T_eq (n - k) k (n + 1) (by omega)]
  simp_rw [e, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  ring

noncomputable def G : ℚ⟦X⟧ := mk fun n => (diag n : ℚ)

lemma G_sub_GN (n : ℕ) : (X : ℚ⟦X⟧) ^ (n + 1) ∣ G - GN (n + 1) := by
  rw [X_pow_dvd_iff]
  intro m hm
  rw [map_sub, G, coeff_mk, GN, map_sum, diag_eq, sub_eq_zero]
  push_cast
  have hsub : Finset.range (m + 1) ⊆ Finset.range (n + 1) := by
    intro j hj; simp at hj ⊢; omega
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, E, coeff_mk, smul_eq_mul]
  · intro i _ hi
    simp only [Finset.mem_range, not_lt] at hi
    rw [map_smul, coeff_E_of_lt (by omega), smul_zero]

lemma Y_G : (1 - X) * Y = B * (1 + X ^ 2 * G) := by
  ext n
  rw [← sub_eq_zero, ← map_sub]
  apply coeff_zero_of_dvd
  have h : (1 - X) * Y - B * (1 + X ^ 2 * G) =
      (1 - X) * (Y - YN (n + 1)) - B * X ^ 2 * (G - GN (n + 1)) := by
    linear_combination (YN_GN n)
  rw [h]
  exact dvd_sub (Dvd.dvd.mul_left (Y_sub_YN _) _) (Dvd.dvd.mul_left (G_sub_GN n) _)

lemma S_sq : S ^ 2 = R := by
  have u : HasSubst (R - 1) := .of_constantCoeff_zero' (by simp [R])
  rw [S, ← coe_substAlgHom u, ← map_pow, sq, ← binomialSeries_add,
    show (1 / 2 : ℚ) + 1 / 2 = (1 : ℕ) by norm_num,
    binomialSeries_nat, pow_one, map_add, map_one, substAlgHom_X]
  ring

lemma S_const : constantCoeff S = 1 := by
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

lemma S_eq : S = B * (1 - 2 * z * Y) := by
  set u := B * (1 - 2 * z * Y) with hu
  have hsq : u ^ 2 = S ^ 2 := by
    rw [S_sq, hu]
    have h1 := Y_eq
    have h2 := B_Binv
    simp only [z, B, R] at h1 h2 ⊢
    linear_combination (-4 * (1 - X - X ^ 2) ^ 2 * (X ^ 3 * Binv ^ 2)) * h1
      + (-4 * (X : ℚ⟦X⟧) ^ 3 * ((1 - X - X ^ 2) * Binv + 1)) * h2
  have hc : constantCoeff u = 1 := by simp [hu, B, z]
  have hne : u + S ≠ 0 := by
    intro h
    have := congrArg constantCoeff h
    rw [map_add, hc, S_const] at this
    norm_num at this
  have : (u - S) * (u + S) = 0 := by linear_combination hsq
  rcases mul_eq_zero.mp this with h | h
  · exact (sub_eq_zero.mp h).symm
  · exact absurd h hne

lemma a_eq_diag (n : ℕ) : a n = (diag n : ℚ) := by
  have h2 : (2 : ℚ⟦X⟧) * (2 : ℚ⟦X⟧)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by simp [map_ofNat])
  have key : (1 - 2 * X - X ^ 3 + (-1 + X) * S) * (2 : ℚ⟦X⟧)⁻¹ = X ^ 5 * G := by
    rw [S_eq]
    have h3 := Y_G
    have h4 := B_Binv
    simp only [z] at h3 h4 ⊢
    simp only [B] at h3 h4 ⊢
    linear_combination (X ^ 5 * G) * h2
      + ((2 : ℚ⟦X⟧)⁻¹ * 2 * X ^ 3 * Binv ^ 2 * (1 - X - X ^ 2)) * h3
      + (2 : ℚ⟦X⟧)⁻¹ * 2 * X ^ 3 * (1 + X ^ 2 * G) * ((1 - X - X ^ 2) * Binv + 1) * h4
  rw [a, key, coeff_X_pow_mul, G, coeff_mk]


end DiagA188460

open DiagA188460 in
theorem OMA.solution : type_of% @OMA.S_oeis_a188460_c2.main := by
  refine ⟨part_i, fun n => (a_eq_diag n).symm, fun n hn => ?_⟩
  have h := part_i n hn
  simp only [a_eq_diag] at h
  linear_combination h
