import OMAStatements.S_oeis_a100099_c2
import Mathlib

/-!
# Proof of `oeis-a100099-c2`

Credit: `@pankajarm`; extending the parent statement and proof of `oeis-a100099` by `@vivanpoddar`
(PR 17439), `@pattie7703` (PR 19509), `@PrimordialAA` (PR 33582), and `@mikkolaaks0` (PR 292477).

1. The parent ODE proof (adapted from `@mikkolaaks0`, PR 292477) proves Mathar's 4th-order
   recurrence for the algebraic generating function proxy `a`.
2. Writing `2 * aSeq n = f n - e n`, where `f n = ∑_{k=0}^{⌊n/2⌋} C(n, k) * 2^(n - 2k)` and
   `e n = if 2 ∣ n then C(n, n/2) else 0`, Pascal's identity gives the first-order recurrence
   `2 * f n - 5 * f (n - 1) = e n - e (n - 1)` for all `n ≥ 1`, hence
   `(2 - 5 * X) * F = 1 + (1 - X) * E`.
3. From `(m + 1) * C(2m + 2, m + 1) = 2 * (2m + 1) * C(2m, m)`, `E` satisfies
   `(1 - 4 * X^2) * D E = 4 * X * E`, whence `D (S * E) = 0` and `S * E = 1`.
4. Combining `2 * aGF = F - E`, `(2 - 5 * X) * F = 1 + (1 - X) * E`, and `S * E = 1` yields
   `aGF = (1 - 4 * X^2 + (-1 + 4 * X) * S) * (4 - 10 * X - 16 * X^2 + 40 * X^3)⁻¹`, proving
   `(aSeq n : ℚ) = a n`, the inverse Chebyshev transform identity at `u = X / (1 + X^2)`, and
   Mathar's recurrence in `ℤ` directly for `aSeq`.
-/

namespace OMA_A100099_C2

open PowerSeries OMA.S_oeis_a100099_c2 Finset

private noncomputable abbrev D := d⁄dX ℚ

private lemma S_sq : S ^ 2 = R := by
  have u : HasSubst (R - 1) := .of_constantCoeff_zero' (by simp [R])
  rw [S, ← coe_substAlgHom u, ← map_pow, sq, ← binomialSeries_add,
    show (1 / 2 : ℚ) + 1 / 2 = (1 : ℕ) by norm_num,
    binomialSeries_nat, pow_one, map_add, map_one, substAlgHom_X]
  ring

private lemma constantCoeff_subst_zero {a f : ℚ⟦X⟧} (ha : constantCoeff a = 0) :
    constantCoeff (f.subst a) = constantCoeff f := by
  have hsub : HasSubst a := .of_constantCoeff_zero' ha
  change MvPowerSeries.constantCoeff (f.subst a) = constantCoeff f
  rw [constantCoeff_subst hsub, finsum_eq_single _ 0]
  · simp [coeff_zero_eq_constantCoeff]
  · intro d hd
    rw [map_pow, show MvPowerSeries.constantCoeff a = constantCoeff a from rfl, ha, zero_pow hd,
      smul_zero]

private lemma S_constantCoeff : constantCoeff S = 1 := by
  rw [S, constantCoeff_subst_zero (by simp [R])]
  simp

private lemma ode (S0 V T : ℚ⟦X⟧) (q : T = V * S0) :
    2 * S0 ^ 2 * V * D T = (2 * S0 ^ 2 * D V + V * D (S0 ^ 2)) * T := by
  rw [q]; simp; ring

private lemma part1 : ∀ n : ℕ, 4 ≤ n →
    (2 * (n : ℚ)) * a n + (-13 * (n : ℚ) + 16) * a (n - 1) + (12 * (n : ℚ) - 32) * a (n - 2)
      + (52 * (n : ℚ) - 116) * a (n - 3) + (-80 * (n : ℚ) + 240) * a (n - 4) = 0 := by
  intro n hn
  obtain ⟨k, rfl⟩ := le_iff_exists_add'.1 hn
  unfold a
  generalize e : (_ * _⁻¹ : ℚ⟦X⟧) = A
  have q :
      C 8 * D A - C 52 * D A * X + C 48 * D A * X ^ 2 + C 208 * D A * X ^ 3
        - C 320 * D A * X ^ 4 + C 12 * A - C 32 * A * X + C 160 * A * X ^ 2 - C 320 * A * X ^ 3 =
      C 8 - C 8 * X := by
    refine mul_left_cancel₀ (a := (-1 + 4 * X ^ 2 : ℚ⟦X⟧))
      (ne_of_apply_ne constantCoeff (by simp [map_ofNat])) ?_
    have h := ode S (-1 + 4 * X)
      (A * (4 - 10 * X - 16 * X ^ 2 + 40 * X ^ 3) - (1 - 4 * X ^ 2))
      (by rw [← e, mul_assoc, PowerSeries.inv_mul_cancel]; ring; simp [map_ofNat])
    simp [S_sq, R, ← map_ofNat C] at h
    simp only [map_ofNat] at h ⊢
    linear_combination h
  have c := congrArg (coeff (k + 3)) q
  rcases k with _ | k <;> simp [coeff_mul_X_pow', coeff_derivative] at c ⊢ <;>
    linear_combination 1 / 4 * c

private def fSeq (n : ℕ) : ℕ :=
  ∑ k ∈ range (n / 2 + 1), n.choose k * 2 ^ (n - 2 * k)

private def eSeq (n : ℕ) : ℕ :=
  if 2 ∣ n then n.choose (n / 2) else 0

private lemma two_mul_aSeq_add_eSeq (n : ℕ) : 2 * aSeq n + eSeq n = fSeq n := by
  unfold aSeq eSeq fSeq
  rw [mul_sum]
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · have hdiv : 2 * m / 2 = m := by omega
    rw [if_pos (dvd_mul_right 2 m), hdiv, sum_range_succ, sum_range_succ]
    have h0 : 2 * ((2 * m).choose m * b (2 * m - 2 * m)) = 0 := by
      simp [b]
    have h1 : (2 * m).choose m * 2 ^ (2 * m - 2 * m) = (2 * m).choose m := by
      simp
    rw [h0, h1, add_zero]
    congr 1
    refine sum_congr rfl fun k hk => ?_
    have hkm : k < m := mem_range.mp hk
    have hpos : 2 * m - 2 * k = (2 * m - 2 * k - 1) + 1 := by omega
    rw [hpos, b, ← mul_assoc, mul_comm 2 _, mul_assoc, ← pow_succ']
  · have hdiv : (2 * m + 1) / 2 = m := by omega
    rw [if_neg (by omega), hdiv, add_zero]
    refine sum_congr rfl fun k hk => ?_
    have hkm : k < m + 1 := mem_range.mp hk
    have hpos : 2 * m + 1 - 2 * k = (2 * m - 2 * k) + 1 := by omega
    rw [hpos, b, ← mul_assoc, mul_comm 2 _, mul_assoc, ← pow_succ']

private lemma two_mul_choose_pred_half (m : ℕ) (hm : 1 ≤ m) :
    2 * (2 * m - 1).choose m = (2 * m).choose m := by
  obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
  have h1 : 2 * (r + 1) - 1 = 2 * r + 1 := by omega
  have h2 : 2 * (r + 1) = (2 * r + 1) + 1 := by omega
  rw [h1, h2]
  conv_rhs => rw [Nat.choose_succ_succ]
  rw [Nat.choose_symm_of_eq_add (by omega : 2 * r + 1 = (r + 1) + r)]
  ring

private lemma fSeq_rec_even (m : ℕ) (hm : 1 ≤ m) :
    2 * fSeq (2 * m) = 5 * fSeq (2 * m - 1) + (2 * m).choose m := by
  unfold fSeq
  have hd1 : 2 * m / 2 = m := by omega
  have hd2 : (2 * m - 1) / 2 = m - 1 := by omega
  rw [hd1, hd2, show m - 1 + 1 = m by omega]
  have hsplit :
      ∑ k ∈ range (m + 1), (2 * m).choose k * 2 ^ (2 * m - 2 * k) =
        2 * (∑ k ∈ range m, (2 * m - 1).choose k * 2 ^ (2 * m - 1 - 2 * k)) +
          (2 * m - 1).choose m +
          ∑ k ∈ range m, (2 * m - 1).choose k * 2 ^ (2 * m - 2 * (k + 1)) := by
    rw [sum_range_succ']
    have h0 : (2 * m).choose 0 * 2 ^ (2 * m - 2 * 0) = 2 * ((2 * m - 1).choose 0 * 2 ^ (2 * m - 1 - 2 * 0)) := by
      simp only [Nat.choose_zero_right, one_mul, mul_zero, Nat.sub_zero]
      rw [← pow_succ', show 2 * m - 1 + 1 = 2 * m by omega]
    have hpascal :
        ∑ k ∈ range m, (2 * m).choose (k + 1) * 2 ^ (2 * m - 2 * (k + 1)) =
          ∑ k ∈ range m, (2 * m - 1).choose (k + 1) * 2 ^ (2 * m - 2 * (k + 1)) +
          ∑ k ∈ range m, (2 * m - 1).choose k * 2 ^ (2 * m - 2 * (k + 1)) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun k _ => ?_
      have h2m : 2 * m = (2 * m - 1) + 1 := by omega
      conv_lhs => arg 1; rw [h2m, Nat.choose_succ_succ]
      ring
    rw [hpascal, h0]
    have hshift :
        2 * ((2 * m - 1).choose 0 * 2 ^ (2 * m - 1 - 2 * 0)) +
          ∑ k ∈ range m, (2 * m - 1).choose (k + 1) * 2 ^ (2 * m - 2 * (k + 1)) =
        2 * (∑ k ∈ range m, (2 * m - 1).choose k * 2 ^ (2 * m - 1 - 2 * k)) +
          (2 * m - 1).choose m := by
      have hm1 : 1 ≤ m := hm
      obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
      rw [sum_range_succ (fun k => (2 * (r + 1) - 1).choose (k + 1) * 2 ^ (2 * (r + 1) - 2 * (k + 1))) r]
      rw [sum_range_succ' (fun k => (2 * (r + 1) - 1).choose k * 2 ^ (2 * (r + 1) - 1 - 2 * k)) r]
      have hlast : 2 * (r + 1) - 2 * (r + 1) = 0 := by omega
      rw [hlast, pow_zero, mul_one]
      have hmid :
          ∑ k ∈ range r, (2 * (r + 1) - 1).choose (k + 1) * 2 ^ (2 * (r + 1) - 2 * (k + 1)) =
            2 * ∑ k ∈ range r, (2 * (r + 1) - 1).choose (k + 1) * 2 ^ (2 * (r + 1) - 1 - 2 * (k + 1)) := by
        rw [mul_sum]
        refine sum_congr rfl fun k hk => ?_
        have hkr : k < r := mem_range.mp hk
        rw [show 2 * ((2 * (r + 1) - 1).choose (k + 1) * 2 ^ (2 * (r + 1) - 1 - 2 * (k + 1))) =
            (2 * (r + 1) - 1).choose (k + 1) * (2 * 2 ^ (2 * (r + 1) - 1 - 2 * (k + 1))) by ring,
          ← pow_succ']
        congr 2
        omega
      rw [hmid]
      ring
    linarith
  have hhalf :
      2 * (∑ k ∈ range m, (2 * m - 1).choose k * 2 ^ (2 * m - 2 * (k + 1))) =
        ∑ k ∈ range m, (2 * m - 1).choose k * 2 ^ (2 * m - 1 - 2 * k) := by
    rw [mul_sum]
    refine sum_congr rfl fun k hk => ?_
    have hkm : k < m := mem_range.mp hk
    rw [← mul_assoc, mul_comm 2 _, mul_assoc, ← pow_succ']
    congr 2
    omega
  have hc := two_mul_choose_pred_half m hm
  linarith

private lemma fSeq_rec_odd (m : ℕ) :
    2 * fSeq (2 * m + 1) + (2 * m).choose m = 5 * fSeq (2 * m) := by
  unfold fSeq
  have hd1 : (2 * m + 1) / 2 = m := by omega
  have hd2 : 2 * m / 2 = m := by omega
  rw [hd1, hd2]
  have hsplit :
      ∑ k ∈ range (m + 1), (2 * m + 1).choose k * 2 ^ (2 * m + 1 - 2 * k) =
        2 * (∑ k ∈ range (m + 1), (2 * m).choose k * 2 ^ (2 * m - 2 * k)) +
          ∑ k ∈ range m, (2 * m).choose k * 2 ^ (2 * m + 1 - 2 * (k + 1)) := by
    rw [sum_range_succ', sum_range_succ']
    have h0 : (2 * m + 1).choose 0 * 2 ^ (2 * m + 1 - 2 * 0) =
        2 * ((2 * m).choose 0 * 2 ^ (2 * m - 2 * 0)) := by
      simp [pow_succ']
    have hpascal :
        ∑ k ∈ range m, (2 * m + 1).choose (k + 1) * 2 ^ (2 * m + 1 - 2 * (k + 1)) =
          2 * (∑ k ∈ range m, (2 * m).choose (k + 1) * 2 ^ (2 * m - 2 * (k + 1))) +
          ∑ k ∈ range m, (2 * m).choose k * 2 ^ (2 * m + 1 - 2 * (k + 1)) := by
      rw [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun k hk => ?_
      have hkm : k < m := mem_range.mp hk
      rw [Nat.choose_succ_succ, add_mul]
      have hpow : 2 ^ (2 * m + 1 - 2 * (k + 1)) = 2 * 2 ^ (2 * m - 2 * (k + 1)) := by
        rw [← pow_succ']
        congr 1
        omega
      have hterm :
          (2 * m).choose (k + 1) * 2 ^ (2 * m + 1 - 2 * (k + 1)) =
            2 * ((2 * m).choose (k + 1) * 2 ^ (2 * m - 2 * (k + 1))) := by
        rw [hpow]; ring
      rw [hterm]
      ring
    rw [h0, hpascal]
    ring
  have hhalf :
      2 * (∑ k ∈ range m, (2 * m).choose k * 2 ^ (2 * m + 1 - 2 * (k + 1))) + (2 * m).choose m =
        ∑ k ∈ range (m + 1), (2 * m).choose k * 2 ^ (2 * m - 2 * k) := by
    rw [sum_range_succ, mul_sum]
    have hlast : (2 * m).choose m * 2 ^ (2 * m - 2 * m) = (2 * m).choose m := by simp
    rw [hlast]
    congr 1
    refine sum_congr rfl fun k hk => ?_
    have hkm : k < m := mem_range.mp hk
    rw [← mul_assoc, mul_comm 2 _, mul_assoc, ← pow_succ']
    congr 2
    omega
  linarith

private lemma fSeq_rec_rat (n : ℕ) (hn : 1 ≤ n) :
    2 * (fSeq n : ℚ) - 5 * (fSeq (n - 1) : ℚ) = (eSeq n : ℚ) - (eSeq (n - 1) : ℚ) := by
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · have hm : 1 ≤ m := by omega
    have h := fSeq_rec_even m hm
    have he1 : eSeq (2 * m) = (2 * m).choose m := by
      simp [eSeq, show 2 * m / 2 = m by omega]
    have he2 : eSeq (2 * m - 1) = 0 := by
      simp [eSeq, show ¬ 2 ∣ 2 * m - 1 by omega]
    rw [he1, he2]
    have hq : (2 * fSeq (2 * m) : ℚ) = (5 * fSeq (2 * m - 1) + (2 * m).choose m : ℚ) := by
      exact_mod_cast h
    push_cast at hq ⊢
    linarith
  · have h := fSeq_rec_odd m
    have he1 : eSeq (2 * m + 1) = 0 := by
      simp [eSeq, show ¬ 2 ∣ 2 * m + 1 by omega]
    have he2 : eSeq (2 * m) = (2 * m).choose m := by
      simp [eSeq, show 2 * m / 2 = m by omega]
    simp only [Nat.add_sub_cancel]
    rw [he1, he2]
    have hq : (2 * fSeq (2 * m + 1) + (2 * m).choose m : ℚ) = (5 * fSeq (2 * m) : ℚ) := by
      exact_mod_cast h
    push_cast at hq ⊢
    linarith

private noncomputable def Fgf : ℚ⟦X⟧ := mk fun n => (fSeq n : ℚ)
private noncomputable def Egf : ℚ⟦X⟧ := mk fun n => (eSeq n : ℚ)

private lemma Fgf_rel : (2 - 5 * X) * Fgf = 1 + (1 - X) * Egf := by
  ext n
  cases n with
  | zero =>
    simp [Fgf, Egf, fSeq, eSeq, map_ofNat]; norm_num
  | succ m =>
    have h := fSeq_rec_rat (m + 1) (by omega)
    simp only [Nat.add_sub_cancel] at h
    rw [sub_mul, sub_mul, one_mul, map_sub, map_add, map_sub, coeff_one,
      if_neg (Nat.succ_ne_zero m), zero_add,
      ← map_ofNat C 2, ← map_ofNat C 5,
      coeff_C_mul, mul_assoc, coeff_C_mul, mul_comm X Fgf, coeff_succ_mul_X,
      mul_comm X Egf, coeff_succ_mul_X]
    simp only [Fgf, Egf, coeff_mk]
    linarith

private lemma central_binom_step (m : ℕ) :
    (m + 1) * (2 * m + 2).choose (m + 1) = 2 * (2 * m + 1) * (2 * m).choose m := by
  have h := Nat.succ_mul_centralBinom_succ m
  simpa [Nat.centralBinom_eq_two_mul_choose, mul_add] using h

private lemma R_mul_D_Egf : R * D Egf = 4 * X * Egf := by
  ext n
  rw [R, sub_mul, one_mul, map_sub,
    ← map_ofNat C 4, mul_assoc (C 4) (X ^ 2), mul_assoc (C 4) X,
    coeff_C_mul, coeff_C_mul,
    coeff_X_pow_mul', coeff_derivative, mul_comm X Egf]
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · cases m with
    | zero =>
      simp [Egf, eSeq]
    | succ r =>
      have hle : 2 ≤ 2 * (r + 1) := by omega
      rw [if_pos hle, coeff_derivative]
      conv_rhs => rw [show 2 * (r + 1) = (2 * r + 1) + 1 by omega, coeff_succ_mul_X]
      simp only [Egf, coeff_mk, eSeq, show ¬ 2 ∣ 2 * (r + 1) + 1 by omega,
        show ¬ 2 ∣ 2 * (r + 1) - 2 + 1 by omega, show ¬ 2 ∣ 2 * r + 1 by omega, ↓reduceIte]
      ring
  · have hsucc : 2 * m + 1 + 1 = 2 * (m + 1) := by omega
    rw [coeff_succ_mul_X, hsucc]
    cases m with
    | zero =>
      simp [Egf, eSeq]; norm_num
    | succ r =>
      have hle : 2 ≤ 2 * (r + 1) + 1 := by omega
      rw [if_pos hle, coeff_derivative,
        show 2 * (r + 1) + 1 - 2 = 2 * r + 1 by omega,
        show 2 * r + 1 + 1 = 2 * (r + 1) by omega]
      simp only [Egf, coeff_mk, eSeq, dvd_mul_right, ↓reduceIte,
        show 2 * (r + 1 + 1) / 2 = r + 2 by omega, show 2 * (r + 1) / 2 = r + 1 by omega]
      have hcb := central_binom_step (r + 1)
      have hcbq : (((r + 1 + 1) * (2 * (r + 1) + 2).choose (r + 1 + 1) : ℕ) : ℚ) =
          ((2 * (2 * (r + 1) + 1) * (2 * (r + 1)).choose (r + 1) : ℕ) : ℚ) := by
        exact_mod_cast hcb
      push_cast at hcbq ⊢
      have hidx : 2 * (r + 1 + 1) = 2 * (r + 1) + 2 := by omega
      have hidx2 : r + 2 = r + 1 + 1 := by omega
      rw [hidx, hidx2]
      linarith

private lemma S_mul_Egf : S * Egf = 1 := by
  have hDS : 2 * S * D S = -8 * X := by
    have h := congrArg D S_sq
    simp [R, ← map_ofNat C] at h
    simp only [map_ofNat] at h
    linear_combination h
  have hDSE : D (S * Egf) = 0 := by
    have h1 : 2 * S * R * D (S * Egf) = 0 := by
      have hleib : D (S * Egf) = D S * Egf + S * D Egf := by
        simp [Derivation.leibniz, mul_comm]
      rw [hleib]
      linear_combination R * Egf * hDS + 2 * S ^ 2 * R_mul_D_Egf + 8 * X * Egf * S_sq
    have hu : (2 * S * R : ℚ⟦X⟧) ≠ 0 := by
      intro hz
      have hcc := congrArg constantCoeff hz
      simp [S_constantCoeff, R, map_ofNat] at hcc
    exact (mul_eq_zero.mp h1).resolve_left hu
  ext n
  cases n with
  | zero =>
    simp [coeff_zero_eq_constantCoeff, S_constantCoeff, Egf, eSeq]
  | succ m =>
    have hc := congrArg (coeff m) hDSE
    rw [coeff_derivative, map_zero] at hc
    rw [coeff_one, if_neg (Nat.succ_ne_zero m)]
    have hne : ((m : ℚ) + 1) ≠ 0 := by positivity
    exact (mul_eq_zero.mp (by simpa [mul_comm] using hc)).resolve_left hne

private lemma aGF_eq :
    aGF = (1 - 4 * X ^ 2 + (-1 + 4 * X) * S) *
      (4 - 10 * X - 16 * X ^ 2 + 40 * X ^ 3 : ℚ⟦X⟧)⁻¹ := by
  have h2G : 2 * aGF + Egf = Fgf := by
    ext n
    rw [map_add, ← map_ofNat C 2, coeff_C_mul]
    simp only [aGF, Egf, Fgf, coeff_mk]
    have h := congrArg (Nat.cast (R := ℚ)) (two_mul_aSeq_add_eSeq n)
    push_cast at h
    exact h
  have hmul :
      aGF * (4 - 10 * X - 16 * X ^ 2 + 40 * X ^ 3) = 1 - 4 * X ^ 2 + (-1 + 4 * X) * S := by
    have hfac : (4 - 10 * X - 16 * X ^ 2 + 40 * X ^ 3 : ℚ⟦X⟧) = 2 * (2 - 5 * X) * R := by
      rw [R]; ring
    have hR : (1 - 4 * X ^ 2 : ℚ⟦X⟧) = R := rfl
    rw [hfac, hR]
    linear_combination (2 - 5 * X) * R * h2G + R * Fgf_rel +
      (1 - 4 * X) * Egf * S_sq - (1 - 4 * X) * S * S_mul_Egf
  have hden : constantCoeff (4 - 10 * X - 16 * X ^ 2 + 40 * X ^ 3 : ℚ⟦X⟧) ≠ 0 := by
    simp [map_ofNat]
  exact (PowerSeries.eq_mul_inv_iff_mul_eq hden).mpr hmul

private lemma part2 (n : ℕ) : (aSeq n : ℚ) = a n := by
  have h := congrArg (coeff n) aGF_eq
  simpa [aGF, a] using h

private lemma part3 :
    (1 - 2 * X) *
      ((1 - X ^ 2) * (1 + X ^ 2 : ℚ⟦X⟧)⁻¹ *
        aGF.subst (X * (1 + X ^ 2 : ℚ⟦X⟧)⁻¹)) = X := by
  set P : ℚ⟦X⟧ := 1 + X ^ 2
  have hP0 : constantCoeff P ≠ 0 := by simp [P]
  have hPP : P * P⁻¹ = 1 := PowerSeries.mul_inv_cancel P hP0
  have hPinv : constantCoeff P⁻¹ = 1 := by
    have h := congrArg constantCoeff hPP
    rw [map_mul, map_one] at h
    have hP1 : constantCoeff P = 1 := by simp [P]
    rw [hP1, one_mul] at h
    exact h
  set u : ℚ⟦X⟧ := X * P⁻¹
  have hu0 : constantCoeff u = 0 := by simp [u]
  have hu : HasSubst u := .of_constantCoeff_zero' hu0
  have hPu : P * u = X := by
    show P * (X * P⁻¹) = X
    linear_combination X * hPP
  have hSu : S.subst u = (1 - X ^ 2) * P⁻¹ := by
    have hsq : (S.subst u) ^ 2 = ((1 - X ^ 2) * P⁻¹) ^ 2 := by
      have h1 := congrArg (substAlgHom hu) S_sq
      simp only [map_pow, coe_substAlgHom, R, map_sub, map_one, map_mul, map_ofNat,
        substAlgHom_X] at h1
      have hPdef : P = 1 + X ^ 2 := rfl
      have hudef : u = X * P⁻¹ := rfl
      rw [hudef] at h1
      linear_combination h1 - (1 + P * P⁻¹) * hPP + (P * P⁻¹ + 1) * P⁻¹ * hPdef
    have hdiff : (S.subst u - (1 - X ^ 2) * P⁻¹) * (S.subst u + (1 - X ^ 2) * P⁻¹) = 0 := by
      linear_combination hsq
    have hne : S.subst u + (1 - X ^ 2) * P⁻¹ ≠ 0 := by
      intro hz
      have hcc := congrArg constantCoeff hz
      rw [map_add, constantCoeff_subst_zero hu0, S_constantCoeff] at hcc
      simp [hPinv] at hcc
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hne)
  have hmul :
      aGF * (4 - 10 * X - 16 * X ^ 2 + 40 * X ^ 3) = 1 - 4 * X ^ 2 + (-1 + 4 * X) * S := by
    have hden : constantCoeff (4 - 10 * X - 16 * X ^ 2 + 40 * X ^ 3 : ℚ⟦X⟧) ≠ 0 := by
      simp [map_ofNat]
    exact (PowerSeries.eq_mul_inv_iff_mul_eq hden).mp aGF_eq
  have hsub := congrArg (substAlgHom hu) hmul
  simp only [map_mul, map_add, map_sub, map_one, map_neg, map_pow, map_ofNat,
    coe_substAlgHom, substAlgHom_X] at hsub
  rw [hSu] at hsub
  have hP3 :
      P ^ 3 * (aGF.subst u * (4 - 10 * u - 16 * u ^ 2 + 40 * u ^ 3)) =
        P ^ 3 * (1 - 4 * u ^ 2 + (-1 + 4 * u) * ((1 - X ^ 2) * P⁻¹)) :=
    congrArg (P ^ 3 * ·) hsub
  have hLHS :
      P ^ 3 * (aGF.subst u * (4 - 10 * u - 16 * u ^ 2 + 40 * u ^ 3)) =
        2 * (2 - X) * (1 - X ^ 2) * P * ((1 - 2 * X) * ((1 - X ^ 2) * P⁻¹ * aGF.subst u)) := by
    have hPdef : P = 1 + X ^ 2 := rfl
    linear_combination
      (-10 * P ^ 2 * aGF.subst u - 16 * P * (P * u + X) * aGF.subst u +
        40 * (P ^ 2 * u ^ 2 + P * u * X + X ^ 2) * aGF.subst u) * hPu -
      (2 * (2 - X) * (1 - 2 * X) * (1 - X ^ 2) ^ 2 * aGF.subst u) * hPP +
      (4 * aGF.subst u * (P ^ 2 + P * (1 + X ^ 2) + (1 + X ^ 2) ^ 2) -
        10 * X * aGF.subst u * (P + (1 + X ^ 2)) - 16 * X ^ 2 * aGF.subst u) * hPdef
  have hRHS :
      P ^ 3 * (1 - 4 * u ^ 2 + (-1 + 4 * u) * ((1 - X ^ 2) * P⁻¹)) =
        2 * (2 - X) * (1 - X ^ 2) * P * X := by
    have hPdef : P = 1 + X ^ 2 := rfl
    linear_combination
      (-4 * P * (P * u + X) + 4 * P * (1 - X ^ 2)) * hPu +
      (P ^ 2 * (-1 + 4 * u) * (1 - X ^ 2)) * hPP +
      (P * (P + (1 + X ^ 2)) - P * (1 - X ^ 2) - (1 - X ^ 2) * (P + (1 + X ^ 2)) +
        4 * X * (1 - X ^ 2) - 2 * (2 - X) * (1 - X ^ 2) * X) * hPdef
  have hcancel :
      (2 * (2 - X) * (1 - X ^ 2) * P) *
        ((1 - 2 * X) * ((1 - X ^ 2) * P⁻¹ * aGF.subst u) - X) = 0 := by
    rw [hLHS, hRHS] at hP3
    linear_combination hP3
  have hfac_ne : (2 * (2 - X) * (1 - X ^ 2) * P : ℚ⟦X⟧) ≠ 0 := by
    intro hz
    have hcc := congrArg constantCoeff hz
    simp [P, map_ofNat] at hcc
  exact sub_eq_zero.mp ((mul_eq_zero.mp hcancel).resolve_left hfac_ne)

private lemma part4 : ∀ n : ℕ, 4 ≤ n →
    (2 * (n : ℤ)) * (aSeq n : ℤ) + (-13 * (n : ℤ) + 16) * (aSeq (n - 1) : ℤ)
      + (12 * (n : ℤ) - 32) * (aSeq (n - 2) : ℤ) + (52 * (n : ℤ) - 116) * (aSeq (n - 3) : ℤ)
      + (-80 * (n : ℤ) + 240) * (aSeq (n - 4) : ℤ) = 0 := by
  intro n hn
  have h := part1 n hn
  simp only [← part2] at h
  exact_mod_cast h

end OMA_A100099_C2

theorem OMA.solution : type_of% @OMA.S_oeis_a100099_c2.main :=
  ⟨OMA_A100099_C2.part1, OMA_A100099_C2.part2, OMA_A100099_C2.part3, OMA_A100099_C2.part4⟩
