import OMAStatements.S_oeis_a217333_c2
import Mathlib

/-!
# Proof of oeis-a217333-c2 (NAME exponential-sum g.f., quadratic equation, and Mathar's recurrence for OEIS A217333)

Source: https://oeis.org/A217333 (Paul D. Hanna; R. J. Mathar; Ilya Gutkovskiy)
Text credit: OEIS Foundation, CC BY-SA 4.0
Parent statement on main: statements/oeis-a217333.lean by @vivanpoddar (PR #17683, commit 84f28276ea)
Parent proof on main: first solved by @Genbox (PR #25299, commit 3d7345acb3);
  shortened on main by @jacksundaynature (PR #39955, commit 852ea9f3f4),
  @czm111111 (PR #379226, commit 8962cf5bf4), and
  @Ixionnyu (PR #402755, commit 302a86d2c4)
Corrected edition credit: @pankajarm

Structure of the proof:
1. Parent recurrence (adapted from `@Genbox`, `@jacksundaynature`, `@czm111111`, `@Ixionnyu`):
   `S ^ 2 = R` implies `2 * R * d⁄dX S = d⁄dX R * S`, giving Mathar's recurrence for `a n`.
2. Bivariate Legendre-exponential identity in `PowerSeries K` (with `K = PowerSeries ℚ`,
   `t = X * (1 - X)⁻¹ ∈ K`):
   - Prove the term-by-term binomial identity yielding the 3-term Legendre recurrence
     `(n + 2) P(n+2) - (2n + 3)(1 + t) P(n+1) + (n + 1)(1 - t)^2 P(n) = 0` for
     `P n = ∑_{k=0..n} C(n,k)^2 t^k`.
   - Deduce the ODE `2 * R_t * H_t' + R_t' * H_t = 0` for `H_t = ∑ P(n) u^n`, hence
     `R_t * H_t^2 = 1` and `S_t := R_t * H_t` satisfies `S_t^2 = R_t`, `S_t * H_t = 1`.
   - Set `Q_t := 1 - u * (1 + t) - S_t` and `L_t := ∑_{n≥1} (P(n) / n) u^n`; then
     `u * Q_t' = (H_t + 1) * Q_t` and `u * L_t' = H_t - 1`, so `W_t := Q_t * exp(-L_t)`
     satisfies `u * W_t' = 2 * W_t`, forcing `W_t = 2 * t * u^2` and `Q_t = 2 * t * u^2 * exp(L_t)`.
3. Specialization `evalX : PowerSeries K →+* K` (`u ↦ X`):
   - `evalX L_t = nameLog`, `evalX (exp(L_t)) = nameGF`, and `evalX S_t = (1 - X)⁻¹ * S`.
   - Applying `evalX` to `Q_t = 2 * t * u^2 * exp(L_t)` and multiplying by `1 - X` gives
     `1 - 2 * X - S = 2 * X ^ 3 * nameGF`, yielding `aName n = a n`, Mathar's recurrence for
     `aName`, Gutkovskiy's quadratic equation `(1 - 2*X) * nameGF = 1 - X + X^3 * nameGF^2`,
     and initial values `aName 0..8 = 1, 1, 2, 5, 12, 29, 72, 182, 466`.
-/

namespace OMA.S_oeis_a217333_c2_Proof

open OMA.S_oeis_a217333_c2 PowerSeries Finset

/-! ### Section 1: Parent recurrence for `a` -/

private theorem S_sq : S ^ 2 = R := by
  have u : HasSubst (R - 1) := .of_constantCoeff_zero' (by simp [R])
  rw [S, sq, ← subst_mul u, ← binomialSeries_add, add_halves, ← Nat.cast_one (R := ℚ),
    binomialSeries_nat]
  simp [← coe_substAlgHom u, substAlgHom_X]

private theorem parent_rec : ∀ n : ℕ, 4 ≤ n →
    ((n : ℚ) + 3) * a n + (-4 * (n : ℚ) - 6) * a (n - 1) + (4 * (n : ℚ)) * a (n - 2)
      + (-4 * (n : ℚ) + 6) * a (n - 3) + (4 * (n : ℚ) - 12) * a (n - 4) = 0 := by
  have h : 2 * (R * d⁄dX ℚ S) = d⁄dX ℚ R * S := by
    rw [← S_sq]
    simp
    ring
  intro n hn
  obtain ⟨k, rfl⟩ := le_iff_exists_add'.1 hn
  have c := congr(coeff (k + 6) $h)
  simp (disch := omega) [R, a, coeff_X, ← map_ofNat C, C_inv, add_mul, sub_mul, pow_succ,
    mul_assoc, coeff_derivative] at c ⊢
  linear_combination -1 / 4 * c

/-! ### Section 2: Term-by-term Legendre binomial identity -/

private theorem ch_mul_eq (n k : ℕ) :
    ((k + 1 : ℕ) : ℚ) * (Nat.choose n (k + 1) : ℚ) =
      ((n : ℚ) - (k : ℚ)) * (Nat.choose n k : ℚ) := by
  by_cases hkn : k ≤ n
  · have hnat : (k + 1) * Nat.choose n (k + 1) = (n - k) * Nat.choose n k := by
      have h := Nat.add_one_mul_choose_eq n k
      rw [Nat.choose_succ_succ] at h
      have : (n - k) * Nat.choose n k + (k + 1) * Nat.choose n k = (n + 1) * Nat.choose n k := by
        rw [← add_mul]; congr 1; omega
      linarith
    have hq : ((k + 1 : ℕ) : ℚ) * (Nat.choose n (k + 1) : ℚ) =
        ((n - k : ℕ) : ℚ) * (Nat.choose n k : ℚ) := by exact_mod_cast hnat
    rw [hq, Nat.cast_sub hkn]
  · have h1 : Nat.choose n (k + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    have h2 : Nat.choose n k = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [h1, h2]

private theorem legendre_coeff_id (n k : ℕ) :
    ((n : ℚ) + 2) * (Nat.choose (n + 2) k : ℚ) ^ 2
      - (2 * (n : ℚ) + 3) * ((Nat.choose (n + 1) k : ℚ) ^ 2 +
          (if k = 0 then 0 else (Nat.choose (n + 1) (k - 1) : ℚ) ^ 2))
      + ((n : ℚ) + 1) * ((Nat.choose n k : ℚ) ^ 2
          - 2 * (if k = 0 then 0 else (Nat.choose n (k - 1) : ℚ) ^ 2)
          + (if k ≤ 1 then 0 else (Nat.choose n (k - 2) : ℚ) ^ 2)) = 0 := by
  cases k with
  | zero =>
      simp
      ring
  | succ k' =>
      cases k' with
      | zero =>
          simp [Nat.choose_one_right]
          ring
      | succ j =>
          have hne0 : j + 1 + 1 ≠ 0 := by omega
          have hnotle1 : ¬ j + 1 + 1 ≤ 1 := by omega
          have hsub1 : j + 1 + 1 - 1 = j + 1 := by omega
          have hsub2 : j + 1 + 1 - 2 = j := by omega
          simp only [hne0, hnotle1, ↓reduceIte, hsub1, hsub2]
          set a0 : ℚ := (Nat.choose n (j + 2) : ℚ)
          set b0 : ℚ := (Nat.choose n (j + 1) : ℚ)
          set c0 : ℚ := (Nat.choose n j : ℚ)
          have h11 : (Nat.choose (n + 1) (j + 1) : ℚ) = c0 + b0 := by
            dsimp only [b0, c0]; exact_mod_cast Nat.choose_succ_succ n j
          have h12 : (Nat.choose (n + 1) (j + 2) : ℚ) = b0 + a0 := by
            dsimp only [a0, b0]; exact_mod_cast Nat.choose_succ_succ n (j + 1)
          have h22 : (Nat.choose (n + 2) (j + 2) : ℚ) = c0 + 2 * b0 + a0 := by
            have h := Nat.choose_succ_succ (n + 1) (j + 1)
            have hq : (Nat.choose (n + 2) (j + 2) : ℚ) =
                (Nat.choose (n + 1) (j + 1) : ℚ) + (Nat.choose (n + 1) (j + 2) : ℚ) := by
              exact_mod_cast h
            rw [hq, h11, h12]; ring
          rw [show j + 1 + 1 = j + 2 from rfl, h22, h12, h11]
          have hrel1 : ((j : ℚ) + 2) * a0 = ((n : ℚ) - (j : ℚ) - 1) * b0 := by
            have h := ch_mul_eq n (j + 1)
            push_cast at h
            linarith
          have hrel2 : ((j : ℚ) + 1) * b0 = ((n : ℚ) - (j : ℚ)) * c0 := by
            have h := ch_mul_eq n j
            push_cast at h
            linarith
          by_cases hnj : n = j
          · subst hnj
            have ha0 : a0 = 0 := by
              simp [a0, Nat.choose_eq_zero_of_lt (by omega : n < n + 2)]
            have hb0 : b0 = 0 := by simp [b0]
            rw [ha0, hb0]; ring
          · have hdenom : ((j : ℚ) + 2) * ((n : ℚ) - (j : ℚ)) ≠ 0 := by
              apply mul_ne_zero
              · positivity
              · intro h0
                have : (n : ℚ) = (j : ℚ) := sub_eq_zero.mp h0
                exact hnj (Nat.cast_injective this)
            apply mul_left_cancel₀ hdenom
            rw [mul_zero]
            linear_combination
              (2 * ((n : ℚ) + 2) * ((n : ℚ) - (j : ℚ)) * c0 + 2 * ((n : ℚ) - (j : ℚ)) * b0) * hrel1
              - (2 * ((n : ℚ) + 2) * ((n : ℚ) - (j : ℚ) - 1) * b0 + 2 * ((j : ℚ) + 2) * b0) * hrel2

/-! ### Section 3: Bivariate power series over `K = PowerSeries ℚ` -/

private abbrev K := PowerSeries ℚ

private noncomputable def tK : K := X * (1 - X)⁻¹

private noncomputable def P_t (n : ℕ) : K :=
  ∑ k ∈ range (n + 1), C ((Nat.choose n k : ℚ) ^ 2) * tK ^ k

private theorem P_t_rec (n : ℕ) :
    C ((n : ℚ) + 2) * P_t (n + 2)
      - C (2 * (n : ℚ) + 3) * (1 + tK) * P_t (n + 1)
      + C ((n : ℚ) + 1) * (1 - tK) ^ 2 * P_t n = 0 := by
  have hexpand : ∀ (m : ℕ) (hm : m ≤ n + 2),
      P_t m = ∑ k ∈ range (n + 3), C ((Nat.choose m k : ℚ) ^ 2) * tK ^ k := by
    intro m hm
    unfold P_t
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro k hk hnot
    rw [mem_range] at hk hnot
    have h0 : Nat.choose m k = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [h0]
  have hmul_t : ∀ (m : ℕ) (hm : m ≤ n + 1),
      tK * P_t m = ∑ k ∈ range (n + 3),
        C (if k = 0 then 0 else (Nat.choose m (k - 1) : ℚ) ^ 2) * tK ^ k := by
    intro m hm
    rw [P_t, Finset.mul_sum]
    have hshift :
        ∑ k ∈ range (m + 1), tK * (C ((Nat.choose m k : ℚ) ^ 2) * tK ^ k) =
          ∑ k ∈ range (m + 2), C (if k = 0 then 0 else (Nat.choose m (k - 1) : ℚ) ^ 2) * tK ^ k := by
      symm
      rw [Finset.sum_range_succ']
      simp only [↓reduceIte, map_zero, zero_mul, add_zero, Nat.succ_ne_zero, Nat.add_sub_cancel]
      apply Finset.sum_congr rfl
      intro k _
      rw [pow_succ']
      ring
    rw [hshift]
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro k hk hnot
    rw [mem_range] at hk hnot
    by_cases hk0 : k = 0
    · simp [hk0]
    · have h0 : Nat.choose m (k - 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [hk0, h0]
  have hmul_t2 :
      tK ^ 2 * P_t n = ∑ k ∈ range (n + 3),
        C (if k ≤ 1 then 0 else (Nat.choose n (k - 2) : ℚ) ^ 2) * tK ^ k := by
    rw [P_t, Finset.mul_sum]
    symm
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [zero_le_one, le_refl, ↓reduceIte, map_zero, zero_mul, add_zero]
    apply Finset.sum_congr rfl
    intro k _
    have hnot : ¬ k + 1 + 1 ≤ 1 := by omega
    have hsub : k + 1 + 1 - 2 = k := by omega
    simp only [hnot, ↓reduceIte, hsub]
    rw [pow_add]
    ring
  have h1 : (1 + tK) * P_t (n + 1) = P_t (n + 1) + tK * P_t (n + 1) := by ring
  have h2 : (1 - tK) ^ 2 * P_t n = P_t n - 2 * (tK * P_t n) + tK ^ 2 * P_t n := by ring
  rw [mul_assoc, h1, mul_assoc, h2,
    hmul_t (n + 1) le_rfl, hmul_t n (by omega), hmul_t2,
    hexpand (n + 2) le_rfl, hexpand (n + 1) (by omega), hexpand n (by omega)]
  simp only [mul_add, mul_sub, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_eq_zero
  intro k _
  have hid := legendre_coeff_id n k
  have hidK : C (((n : ℚ) + 2) * (Nat.choose (n + 2) k : ℚ) ^ 2
      - (2 * (n : ℚ) + 3) * ((Nat.choose (n + 1) k : ℚ) ^ 2 +
          (if k = 0 then 0 else (Nat.choose (n + 1) (k - 1) : ℚ) ^ 2))
      + ((n : ℚ) + 1) * ((Nat.choose n k : ℚ) ^ 2
          - 2 * (if k = 0 then 0 else (Nat.choose n (k - 1) : ℚ) ^ 2)
          + (if k ≤ 1 then 0 else (Nat.choose n (k - 2) : ℚ) ^ 2))) * tK ^ k = 0 := by
    rw [hid, map_zero, zero_mul]
  simp only [map_add, map_sub, map_mul, map_ofNat] at hidK ⊢
  linear_combination hidK

private noncomputable def R_t : PowerSeries K :=
  1 - 2 * C (1 + tK) * X + C ((1 - tK) ^ 2) * X ^ 2

private noncomputable def H_t : PowerSeries K :=
  PowerSeries.mk P_t

private noncomputable def L_t : PowerSeries K :=
  PowerSeries.mk fun n => if n = 0 then 0 else C (1 / (n : ℚ)) * P_t n

private theorem derivative_R_t :
    d⁄dX K R_t = -2 * C (1 + tK) + 2 * C ((1 - tK) ^ 2) * X := by
  have hd2 : d⁄dX K (2 : PowerSeries K) = 0 := by
    rw [show (2 : PowerSeries K) = C (2 : K) by rw [map_ofNat], derivative_C]
  unfold R_t
  simp only [map_add, map_sub, Derivation.leibniz, derivative_one, derivative_C, derivative_X,
    derivative_pow, hd2, mul_zero, add_zero, mul_one, zero_sub, smul_eq_mul]
  ring

private theorem H_t_ode : 2 * R_t * d⁄dX K H_t + d⁄dX K R_t * H_t = 0 := by
  rw [derivative_R_t]
  have hL : 2 * R_t * d⁄dX K H_t + (-2 * C (1 + tK) + 2 * C ((1 - tK) ^ 2) * X) * H_t =
      2 * (d⁄dX K H_t - C (2 * (1 + tK)) * (X * d⁄dX K H_t) + C ((1 - tK) ^ 2) * (X ^ 2 * d⁄dX K H_t)
        - C (1 + tK) * H_t + C ((1 - tK) ^ 2) * (X * H_t)) := by
    unfold R_t
    simp only [map_mul, map_ofNat]
    ring
  rw [hL]
  suffices h0 : d⁄dX K H_t - C (2 * (1 + tK)) * (X * d⁄dX K H_t) +
      C ((1 - tK) ^ 2) * (X ^ 2 * d⁄dX K H_t) - C (1 + tK) * H_t +
      C ((1 - tK) ^ 2) * (X * H_t) = 0 by rw [h0, mul_zero]
  apply PowerSeries.ext
  intro n
  rw [map_add, map_sub, map_add, map_sub, map_zero]
  simp only [coeff_C_mul, coeff_derivative, H_t, coeff_mk]
  cases n with
  | zero =>
      have hx0 : ∀ f : PowerSeries K, coeff 0 (X * f) = 0 := fun f => by
        simp [coeff_zero_eq_constantCoeff]
      have hx20 : ∀ f : PowerSeries K, coeff 0 (X ^ 2 * f) = 0 := fun f => by
        simp [coeff_zero_eq_constantCoeff]
      rw [hx0, hx0, hx20]
      simp [P_t, Finset.sum_range_succ]
  | succ m =>
      have hx1 : ∀ f : PowerSeries K, coeff (m + 1) (X * f) = coeff m f :=
        fun f => coeff_succ_X_mul m f
      have hx2 : ∀ f : PowerSeries K, coeff (m + 1) (X ^ 2 * f) =
          if m = 0 then 0 else coeff (m - 1) f := by
        intro f
        rw [sq, mul_assoc, coeff_succ_X_mul]
        cases m with
        | zero => simp [coeff_zero_eq_constantCoeff]
        | succ j => simp [coeff_succ_X_mul]
      rw [hx1, hx1, hx2]
      cases m with
      | zero =>
          simp only [↓reduceIte, mul_zero, add_zero, coeff_derivative, coeff_mk, Nat.cast_zero,
            zero_add, Nat.cast_one]
          have hrec := P_t_rec 0
          simp only [Nat.cast_zero, zero_add, mul_zero] at hrec
          have hC2 : C (2 : ℚ) = (2 : K) := map_ofNat _ 2
          have hC3 : C (3 : ℚ) = (3 : K) := map_ofNat _ 3
          have hC1 : C (1 : ℚ) = (1 : K) := map_one _
          rw [hC2, hC3, hC1] at hrec
          linear_combination hrec
      | succ j =>
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, coeff_derivative,
            coeff_mk]
          have hrec := P_t_rec (j + 1)
          have hNat : ∀ r : ℕ, (r : K) = C (r : ℚ) := fun r => by simp
          have h1 : (((j + 1 + 1 : ℕ) : K) + 1) = C (((j + 1 : ℕ) : ℚ) + 2) := by
            rw [hNat]; simp only [← map_one (C : ℚ →+* K), ← map_add]; push_cast; ring_nf
          have h2' : (2 * (((j + 1 : ℕ) : K) + 1) + 1) = C (2 * ((j + 1 : ℕ) : ℚ) + 3) := by
            rw [hNat]; simp only [← map_ofNat (C : ℚ →+* K), ← map_one (C : ℚ →+* K), ← map_mul,
              ← map_add]; push_cast; ring_nf
          have h3 : (((j + 1 : ℕ) : K) + 1) = C (((j + 1 : ℕ) : ℚ) + 1) := by
            rw [hNat]; simp only [← map_one (C : ℚ →+* K), ← map_add]
          have hj1 : ((j + 1 : ℕ) : K) = (j : K) + 1 := by push_cast; rfl
          linear_combination hrec + P_t (j + 3) * h1 - (1 + tK) * P_t (j + 2) * h2' +
            (1 - tK) ^ 2 * P_t (j + 1) * h3 - (1 - tK) ^ 2 * P_t (j + 1) * hj1

private theorem eq_zero_of_deriv_eq_zero {f : PowerSeries K} (hd : d⁄dX K f = 0)
    (h0 : constantCoeff f = 0) : f = 0 := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero => simpa [coeff_zero_eq_constantCoeff] using h0
  | succ m =>
      have h := congrArg (coeff m) hd
      simp only [coeff_derivative, map_zero] at h
      have hne : ((m + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      have hmul := congrArg (C ((m + 1 : ℕ) : ℚ)⁻¹ * ·) h
      simp only [mul_zero] at hmul
      have hcast : ((m : K) + 1) = C ((m + 1 : ℕ) : ℚ) := by simp
      rw [hcast, mul_comm (coeff (m + 1) f), ← mul_assoc, ← map_mul, inv_mul_cancel₀ hne,
        map_one, one_mul] at hmul
      simpa using hmul

private theorem R_t_mul_H_t_sq : R_t * H_t ^ 2 = 1 := by
  have hd : d⁄dX K (R_t * H_t ^ 2 - 1) = 0 := by
    simp only [map_sub, Derivation.leibniz, derivative_pow, derivative_one, sub_zero,
      smul_eq_mul]
    linear_combination H_t * H_t_ode
  have h0 : constantCoeff (R_t * H_t ^ 2 - 1) = 0 := by
    simp [R_t, H_t, P_t]
  exact sub_eq_zero.mp (eq_zero_of_deriv_eq_zero hd h0)

private noncomputable def S_t : PowerSeries K := R_t * H_t

private theorem S_t_sq : S_t ^ 2 = R_t := by
  unfold S_t
  linear_combination R_t * R_t_mul_H_t_sq

private theorem S_t_mul_H_t : S_t * H_t = 1 := by
  unfold S_t
  linear_combination R_t_mul_H_t_sq

private noncomputable def Q_t : PowerSeries K := 1 - X * C (1 + tK) - S_t

private theorem X_mul_deriv_L_t : X * d⁄dX K L_t = H_t - 1 := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero =>
      simp [coeff_zero_eq_constantCoeff, H_t, P_t]
  | succ m =>
      rw [coeff_succ_X_mul, coeff_derivative, L_t, coeff_mk]
      simp only [Nat.succ_ne_zero, ↓reduceIte, map_sub, H_t, coeff_mk, coeff_one]
      have hcast : ((m : K) + 1) = C ((m + 1 : ℕ) : ℚ) := by simp
      have hne : ((m + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      rw [hcast, sub_zero]
      calc C (1 / ((m + 1 : ℕ) : ℚ)) * P_t (m + 1) * C ((m + 1 : ℕ) : ℚ)
          = (C (1 / ((m + 1 : ℕ) : ℚ)) * C ((m + 1 : ℕ) : ℚ)) * P_t (m + 1) := by ring
        _ = C ((1 / ((m + 1 : ℕ) : ℚ)) * ((m + 1 : ℕ) : ℚ)) * P_t (m + 1) := by rw [← map_mul]
        _ = P_t (m + 1) := by rw [one_div_mul_cancel hne, map_one, one_mul]

private theorem X_mul_deriv_Q_t : X * d⁄dX K Q_t = (H_t + 1) * Q_t := by
  have h2S : 2 * (S_t * d⁄dX K S_t) = d⁄dX K R_t := by
    have h := congrArg (d⁄dX K) S_t_sq
    simpa [derivative_pow] using h
  have hmul : S_t * (X * d⁄dX K Q_t - (H_t + 1) * Q_t) = 0 := by
    have hdQ : d⁄dX K Q_t = -C (1 + tK) - d⁄dX K S_t := by
      unfold Q_t
      simp only [map_sub, Derivation.leibniz, derivative_one, derivative_X, derivative_C,
        mul_zero, zero_sub, smul_eq_mul]
      ring
    rw [hdQ]
    have hR' := derivative_R_t
    have hRt : R_t = 1 - 2 * C (1 + tK) * X + C ((1 - tK) ^ 2) * X ^ 2 := rfl
    have h1 : (2 : PowerSeries K) * (S_t * (X * (-C (1 + tK) - d⁄dX K S_t) - (H_t + 1) * Q_t)) = 0 := by
      unfold Q_t
      linear_combination -X * h2S - X * hR' - 2 * (1 - X * C (1 + tK) - S_t) * S_t_mul_H_t
        + 2 * S_t_sq + 2 * hRt
    have hhalf : (C (C (2 : ℚ)⁻¹) : PowerSeries K) * (2 : PowerSeries K) = 1 := by
      have h2C : (2 : PowerSeries K) = C (C (2 : ℚ)) := by
        rw [map_ofNat, map_ofNat]
      rw [h2C, ← map_mul, ← map_mul]
      norm_num
    have h2' := congrArg ((C (C (2 : ℚ)⁻¹) : PowerSeries K) * ·) h1
    rw [← mul_assoc, hhalf, one_mul, mul_zero] at h2'
    exact h2'
  have hfinal := congrArg (H_t * ·) hmul
  rw [← mul_assoc, mul_comm H_t S_t, S_t_mul_H_t, one_mul, mul_zero] at hfinal
  exact sub_eq_zero.mp hfinal

/-! ### Section 4: Exponential of `L_t` and `Q_t = 2 * C tK * X^2 * exp(L_t)` -/

/-- Explicit formal exponential `∑_{j≥0} (1/j!) F^j` for any `F : PowerSeries K` with `F(0) = 0`. -/
private noncomputable def expK (F : PowerSeries K) : PowerSeries K :=
  PowerSeries.mk fun n =>
    ∑ j ∈ range (n + 1), C ((j.factorial : ℚ)⁻¹) * coeff n (F ^ j)

private theorem coeff_pow_eq_zero_of_lt {R₀ : Type*} [CommSemiring R₀] {F : PowerSeries R₀}
    (hF : constantCoeff F = 0) {j n : ℕ} (h : n < j) : coeff n (F ^ j) = 0 := by
  induction j generalizing n with
  | zero => omega
  | succ j ih =>
      rw [pow_succ, coeff_mul]
      apply Finset.sum_eq_zero
      intro p hp
      rw [HasAntidiagonal.mem_antidiagonal] at hp
      by_cases hp2 : p.2 = 0
      · rw [hp2, coeff_zero_eq_constantCoeff, hF, mul_zero]
      · rw [ih (by omega), zero_mul]

private theorem expK_const (F : PowerSeries K) : constantCoeff (expK F) = 1 := by
  rw [← coeff_zero_eq_constantCoeff, expK, coeff_mk]
  simp

private theorem deriv_expK (F : PowerSeries K) (hF : constantCoeff F = 0) :
    d⁄dX K (expK F) = d⁄dX K F * expK F := by
  apply PowerSeries.ext
  intro n
  rw [coeff_derivative, coeff_mul]
  rw [show coeff (n + 1) (expK F) = ∑ j ∈ range (n + 2), C ((j.factorial : ℚ)⁻¹) * coeff (n + 1) (F ^ j)
    from coeff_mk (n + 1) _]
  rw [Finset.sum_mul, Finset.sum_range_succ']
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, map_one, pow_zero, one_mul, coeff_one,
    Nat.succ_ne_zero, ↓reduceIte, zero_mul, add_zero]
  have hLHS :
      ∑ j ∈ range (n + 1),
        C (((j + 1).factorial : ℚ)⁻¹) * coeff (n + 1) (F ^ (j + 1)) * ((n : K) + 1) =
      ∑ j ∈ range (n + 1), C ((j.factorial : ℚ)⁻¹) * coeff n (d⁄dX K F * F ^ j) := by
    apply Finset.sum_congr rfl
    intro j _
    have hdp : coeff n (d⁄dX K (F ^ (j + 1))) = coeff (n + 1) (F ^ (j + 1)) * ((n : K) + 1) :=
      coeff_derivative (F ^ (j + 1)) n
    have hdp2 : d⁄dX K (F ^ (j + 1)) = ((j + 1 : ℕ) : PowerSeries K) * F ^ j * d⁄dX K F := by
      rw [derivative_pow, Nat.add_sub_cancel]
    rw [hdp2] at hdp
    have hcoeff_j : coeff n (((j + 1 : ℕ) : PowerSeries K) * F ^ j * d⁄dX K F) =
        ((j + 1 : ℕ) : K) * coeff n (d⁄dX K F * F ^ j) := by
      rw [mul_assoc, show F ^ j * d⁄dX K F = d⁄dX K F * F ^ j by ring,
        show ((j + 1 : ℕ) : PowerSeries K) = C ((j + 1 : ℕ) : K) by simp, coeff_C_mul]
    rw [hcoeff_j] at hdp
    have hfact : C (((j + 1).factorial : ℚ)⁻¹) * ((j + 1 : ℕ) : K) = C ((j.factorial : ℚ)⁻¹) := by
      have hne : ((j + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      rw [show ((j + 1 : ℕ) : K) = C ((j + 1 : ℕ) : ℚ) by simp, ← map_mul,
        Nat.factorial_succ, Nat.cast_mul, mul_inv, mul_comm ((j + 1 : ℕ) : ℚ)⁻¹, mul_assoc,
        inv_mul_cancel₀ hne, mul_one]
    calc C (((j + 1).factorial : ℚ)⁻¹) * coeff (n + 1) (F ^ (j + 1)) * ((n : K) + 1)
        = C (((j + 1).factorial : ℚ)⁻¹) * (coeff (n + 1) (F ^ (j + 1)) * ((n : K) + 1)) := by ring
      _ = C (((j + 1).factorial : ℚ)⁻¹) * (((j + 1 : ℕ) : K) * coeff n (d⁄dX K F * F ^ j)) := by
          rw [← hdp]
      _ = C ((j.factorial : ℚ)⁻¹) * coeff n (d⁄dX K F * F ^ j) := by
          rw [← mul_assoc, hfact]
  rw [hLHS]
  have hRHS :
      ∑ p ∈ antidiagonal n, coeff p.1 (d⁄dX K F) * coeff p.2 (expK F) =
      ∑ j ∈ range (n + 1), C ((j.factorial : ℚ)⁻¹) * coeff n (d⁄dX K F * F ^ j) := by
    have hpad : ∀ p ∈ antidiagonal n,
        coeff p.2 (expK F) = ∑ j ∈ range (n + 1), C ((j.factorial : ℚ)⁻¹) * coeff p.2 (F ^ j) := by
      intro p hp
      rw [HasAntidiagonal.mem_antidiagonal] at hp
      rw [expK, coeff_mk]
      apply Finset.sum_subset (Finset.range_mono (by omega))
      intro j hj hnot
      rw [mem_range] at hj hnot
      rw [coeff_pow_eq_zero_of_lt hF (by omega), mul_zero]
    rw [Finset.sum_congr rfl (fun p hp => by rw [hpad p hp, Finset.mul_sum]), Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [coeff_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    ring
  rw [hRHS]

private theorem expK_mul_neg (F : PowerSeries K) (hF : constantCoeff F = 0) :
    expK F * expK (-F) = 1 := by
  have hneg : constantCoeff (-F) = 0 := by simp [hF]
  have hd : d⁄dX K (expK F * expK (-F) - 1) = 0 := by
    simp only [map_sub, Derivation.leibniz, derivative_one, sub_zero, deriv_expK F hF,
      deriv_expK (-F) hneg, map_neg, smul_eq_mul]
    ring
  have h0 : constantCoeff (expK F * expK (-F) - 1) = 0 := by
    simp [expK_const]
  exact sub_eq_zero.mp (eq_zero_of_deriv_eq_zero hd h0)

private theorem Q_t_eq : Q_t = 2 * C tK * X ^ 2 * expK L_t := by
  have hL0 : constantCoeff L_t = 0 := by simp [L_t]
  have hL0' : constantCoeff (-L_t) = 0 := by simp [hL0]
  set W := Q_t * expK (-L_t)
  have hW_ode : X * d⁄dX K W = 2 * W := by
    have hd : d⁄dX K W = d⁄dX K Q_t * expK (-L_t) - Q_t * (d⁄dX K L_t * expK (-L_t)) := by
      simp only [W, Derivation.leibniz, deriv_expK (-L_t) hL0', map_neg, smul_eq_mul]
      ring
    rw [hd]
    calc X * (d⁄dX K Q_t * expK (-L_t) - Q_t * (d⁄dX K L_t * expK (-L_t)))
        = (X * d⁄dX K Q_t - Q_t * (X * d⁄dX K L_t)) * expK (-L_t) := by ring
      _ = ((H_t + 1) * Q_t - Q_t * (H_t - 1)) * expK (-L_t) := by
          rw [X_mul_deriv_Q_t, X_mul_deriv_L_t]
      _ = 2 * W := by simp only [W]; ring
  have h2tX2 : (2 : PowerSeries K) * C tK * X ^ 2 = C (2 * tK) * X ^ 2 := by
    simp only [map_mul, map_ofNat]
  have hW_eq : W = 2 * C tK * X ^ 2 := by
    apply PowerSeries.ext
    intro n
    by_cases hn2 : n = 2
    · subst hn2
      have hR_eq : R_t = 1 - C (2 * (1 + tK)) * X + C ((1 - tK) ^ 2) * X ^ 2 := by
        unfold R_t
        simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat]
      have hR0 : coeff 0 R_t = 1 := by
        rw [hR_eq, map_add, map_sub, coeff_one, coeff_C_mul, coeff_X, coeff_C_mul, coeff_X_pow]
        simp
      have hR1 : coeff 1 R_t = -2 * (1 + tK) := by
        rw [hR_eq, map_add, map_sub, coeff_one, coeff_C_mul, coeff_X, coeff_C_mul, coeff_X_pow]
        simp
      have hR2 : coeff 2 R_t = (1 - tK) ^ 2 := by
        rw [hR_eq, map_add, map_sub, coeff_one, coeff_C_mul, coeff_X, coeff_C_mul, coeff_X_pow]
        simp
      have hQ0 : coeff 0 Q_t = 0 := by
        simp [Q_t, S_t, R_t, H_t, P_t, coeff_zero_eq_constantCoeff]
      have hS1 : coeff 1 S_t = -(1 + tK) := by
        rw [show S_t = R_t * H_t from rfl, coeff_mul, Finset.Nat.sum_antidiagonal_succ,
          Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
        have hP0 : coeff 0 H_t = 1 := by simp [H_t, P_t]
        have hP1 : coeff 1 H_t = 1 + tK := by simp [H_t, P_t, Finset.sum_range_succ]
        rw [hP0, hP1, hR0, hR1]
        ring
      have hQ1 : coeff 1 Q_t = 0 := by
        simp [Q_t, hS1]
      have hQ2 : coeff 2 Q_t = 2 * tK := by
        have hS2 : coeff 2 S_t = -2 * tK := by
          have hsq := congrArg (coeff 2) S_t_sq
          rw [sq, coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ,
            Finset.Nat.antidiagonal_zero, Finset.sum_singleton] at hsq
          have hS0 : coeff 0 S_t = 1 := by
            simp [S_t, R_t, H_t, P_t, coeff_zero_eq_constantCoeff]
          rw [hS0, hS1, hR2] at hsq
          have h2S : (2 : K) * coeff 2 S_t = (2 : K) * (-2 * tK) := by linear_combination hsq
          have hhalf : C (2 : ℚ)⁻¹ * (2 : K) = 1 := by
            rw [show (2 : K) = C (2 : ℚ) by rw [map_ofNat], ← map_mul]; norm_num
          have hfin := congrArg (C (2 : ℚ)⁻¹ * ·) h2S
          rw [← mul_assoc, ← mul_assoc, hhalf, one_mul, one_mul] at hfin
          exact hfin
        simp [Q_t, hS2]
      have hW2 : coeff 2 W = coeff 2 Q_t := by
        rw [show W = Q_t * expK (-L_t) from rfl, coeff_mul,
          Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ,
          Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
        simp [hQ0, hQ1, coeff_zero_eq_constantCoeff, expK_const]
      rw [hW2, hQ2, h2tX2, coeff_C_mul, coeff_X_pow]
      simp
    · rw [h2tX2, coeff_C_mul, coeff_X_pow, if_neg hn2, mul_zero]
      have hode := congrArg (coeff n) hW_ode
      rw [two_mul, map_add] at hode
      cases n with
      | zero =>
          simp only [coeff_zero_eq_constantCoeff, map_mul, constantCoeff_X, zero_mul] at hode
          have h2 : (2 : K) * coeff 0 W = 0 := by
            rw [coeff_zero_eq_constantCoeff]; linear_combination -hode
          have hhalf : C (2 : ℚ)⁻¹ * (2 : K) = 1 := by
            rw [show (2 : K) = C (2 : ℚ) by rw [map_ofNat], ← map_mul]; norm_num
          have hfin := congrArg (C (2 : ℚ)⁻¹ * ·) h2
          rw [← mul_assoc, hhalf, one_mul, mul_zero] at hfin
          exact hfin
      | succ m =>
          rw [coeff_succ_X_mul, coeff_derivative] at hode
          have hdiff : C (((m + 1 : ℕ) : ℚ) - 2) * coeff (m + 1) W = 0 := by
            have hcast : ((m : K) + 1) = C ((m + 1 : ℕ) : ℚ) := by simp
            rw [map_sub, ← hcast, show C (2 : ℚ) = (2 : K) by rw [map_ofNat]]
            linear_combination hode
          have hne : ((m + 1 : ℕ) : ℚ) - 2 ≠ 0 := by
            intro h0
            have hEq : ((m + 1 : ℕ) : ℚ) = ((2 : ℕ) : ℚ) := by
              rw [Nat.cast_ofNat]; linarith
            exact hn2 (Nat.cast_injective hEq)
          have hfin := congrArg (C (((m + 1 : ℕ) : ℚ) - 2)⁻¹ * ·) hdiff
          rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hne, map_one, one_mul, mul_zero] at hfin
          exact hfin
  calc Q_t = Q_t * (expK (-L_t) * expK L_t) := by
        rw [mul_comm (expK (-L_t)), expK_mul_neg L_t hL0, mul_one]
    _ = W * expK L_t := by rw [mul_assoc]
    _ = 2 * C tK * X ^ 2 * expK L_t := by rw [hW_eq]

/-! ### Section 5: Specialization `evalX : PowerSeries K →+* K` (`u ↦ X`) -/

private noncomputable def evalXFun (F : PowerSeries K) : K :=
  PowerSeries.mk fun m => ∑ n ∈ range (m + 1), coeff (m - n) (coeff n F)

private theorem evalXFun_add (F G : PowerSeries K) :
    evalXFun (F + G) = evalXFun F + evalXFun G := by
  ext m
  simp [evalXFun, Finset.sum_add_distrib]

private theorem evalXFun_one : evalXFun 1 = 1 := by
  ext m
  simp only [evalXFun, coeff_mk, coeff_one]
  rw [Finset.sum_eq_single 0]
  · simp [coeff_one]
  · intro n _ hn; simp [hn]
  · intro h; exact absurd (mem_range.mpr (Nat.succ_pos m)) h

private theorem evalXFun_mul (F G : PowerSeries K) :
    evalXFun (F * G) = evalXFun F * evalXFun G := by
  ext m
  simp only [evalXFun, coeff_mk, coeff_mul]
  have hLHS :
      ∑ n ∈ range (m + 1),
        coeff (m - n) (∑ p ∈ antidiagonal n, coeff p.1 F * coeff p.2 G) =
      ∑ p ∈ antidiagonal m,
        (∑ a ∈ range (p.1 + 1), coeff (p.1 - a) (coeff a F)) *
        (∑ b ∈ range (p.2 + 1), coeff (p.2 - b) (coeff b G)) := by
    simp only [map_sum, coeff_mul]
    have hL :
        ∑ n ∈ range (m + 1), ∑ p ∈ antidiagonal n, ∑ q ∈ antidiagonal (m - n),
          coeff q.1 (coeff p.1 F) * coeff q.2 (coeff p.2 G) =
        ∑ s ∈ (range (m + 1) ×ˢ (range (m + 1) ×ˢ range (m + 1))).filter
            (fun s => s.1 + s.2.1 + s.2.2 ≤ m),
          coeff s.2.2 (coeff s.1 F) * coeff (m - (s.1 + s.2.1 + s.2.2)) (coeff s.2.1 G) := by
      rw [Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_bij (fun x _ => (x.1.2.1, x.1.2.2, x.2.1)) ?_ ?_ ?_ ?_
      · intro x hx
        simp only [mem_sigma, mem_range, HasAntidiagonal.mem_antidiagonal] at hx
        simp only [mem_filter, Finset.mem_product, mem_range]
        omega
      · intro x₁ hx₁ x₂ hx₂ hEq
        simp only [mem_sigma, mem_range, HasAntidiagonal.mem_antidiagonal] at hx₁ hx₂
        simp only [Prod.mk.injEq] at hEq
        rcases x₁ with ⟨⟨n₁, ⟨a₁, b₁⟩⟩, ⟨c₁, d₁⟩⟩
        rcases x₂ with ⟨⟨n₂, ⟨a₂, b₂⟩⟩, ⟨c₂, d₂⟩⟩
        simp only at hx₁ hx₂ hEq
        have ha : a₁ = a₂ := hEq.1
        have hb : b₁ = b₂ := hEq.2.1
        have hc : c₁ = c₂ := hEq.2.2
        have hn : n₁ = n₂ := by omega
        have hd : d₁ = d₂ := by omega
        subst ha hb hc hn hd; rfl
      · intro s hs
        simp only [mem_filter, Finset.mem_product, mem_range] at hs
        refine ⟨⟨⟨s.1 + s.2.1, (s.1, s.2.1)⟩, (s.2.2, m - (s.1 + s.2.1 + s.2.2))⟩, ?_, rfl⟩
        simp only [mem_sigma, mem_range, HasAntidiagonal.mem_antidiagonal]
        refine ⟨⟨by omega, trivial⟩, by omega⟩
      · intro x hx
        simp only [mem_sigma, mem_range, HasAntidiagonal.mem_antidiagonal] at hx
        have hd : m - (x.1.2.1 + x.1.2.2 + x.2.1) = x.2.2 := by omega
        rw [hd]
    have hR :
        ∑ p ∈ antidiagonal m,
          (∑ a ∈ range (p.1 + 1), coeff (p.1 - a) (coeff a F)) *
          (∑ b ∈ range (p.2 + 1), coeff (p.2 - b) (coeff b G)) =
        ∑ s ∈ (range (m + 1) ×ˢ (range (m + 1) ×ˢ range (m + 1))).filter
            (fun s => s.1 + s.2.1 + s.2.2 ≤ m),
          coeff s.2.2 (coeff s.1 F) * coeff (m - (s.1 + s.2.1 + s.2.2)) (coeff s.2.1 G) := by
      have hdist :
          ∑ p ∈ antidiagonal m,
            (∑ a ∈ range (p.1 + 1), coeff (p.1 - a) (coeff a F)) *
            (∑ b ∈ range (p.2 + 1), coeff (p.2 - b) (coeff b G)) =
          ∑ p ∈ antidiagonal m, ∑ a ∈ range (p.1 + 1), ∑ b ∈ range (p.2 + 1),
            coeff (p.1 - a) (coeff a F) * coeff (p.2 - b) (coeff b G) := by
        apply Finset.sum_congr rfl
        intro p _
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro a _
        rw [Finset.mul_sum]
      rw [hdist, Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_bij (fun x _ => (x.1.2, x.2, x.1.1.1 - x.1.2)) ?_ ?_ ?_ ?_
      · intro x hx
        simp only [mem_sigma, HasAntidiagonal.mem_antidiagonal, mem_range] at hx
        simp only [mem_filter, Finset.mem_product, mem_range]
        omega
      · intro x₁ hx₁ x₂ hx₂ hEq
        simp only [mem_sigma, HasAntidiagonal.mem_antidiagonal, mem_range] at hx₁ hx₂
        simp only [Prod.mk.injEq] at hEq
        rcases x₁ with ⟨⟨⟨p1₁, p2₁⟩, a₁⟩, b₁⟩
        rcases x₂ with ⟨⟨⟨p1₂, p2₂⟩, a₂⟩, b₂⟩
        simp only at hx₁ hx₂ hEq
        have ha : a₁ = a₂ := hEq.1
        have hb : b₁ = b₂ := hEq.2.1
        have hp1 : p1₁ = p1₂ := by omega
        have hp2 : p2₁ = p2₂ := by omega
        subst ha hb hp1 hp2; rfl
      · intro s hs
        simp only [mem_filter, Finset.mem_product, mem_range] at hs
        refine ⟨⟨⟨(s.1 + s.2.2, m - (s.1 + s.2.2)), s.1⟩, s.2.1⟩, ?_, ?_⟩
        · simp only [mem_sigma, HasAntidiagonal.mem_antidiagonal, mem_range]; omega
        · simp only [Nat.add_sub_cancel_left]
      · intro x hx
        simp only [mem_sigma, HasAntidiagonal.mem_antidiagonal, mem_range] at hx
        have hd : m - (x.1.2 + x.2 + (x.1.1.1 - x.1.2)) = x.1.1.2 - x.2 := by omega
        rw [hd]
    rw [hL, hR]
  exact hLHS

private noncomputable def evalX : PowerSeries K →+* K where
  toFun := evalXFun
  map_one' := evalXFun_one
  map_mul' := evalXFun_mul
  map_zero' := by ext m; simp [evalXFun]
  map_add' := evalXFun_add

private theorem evalX_coeff (F : PowerSeries K) (m : ℕ) :
    coeff m (evalX F) = ∑ n ∈ range (m + 1), coeff (m - n) (coeff n F) := by
  simp only [evalX, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, evalXFun, coeff_mk]

private theorem evalX_C (c : K) : evalX (C c) = c := by
  ext m
  rw [evalX_coeff]
  rw [Finset.sum_eq_single 0]
  · simp [coeff_C]
  · intro n _ hn; simp [coeff_C, hn]
  · intro h; exact absurd (mem_range.mpr (Nat.succ_pos m)) h

private theorem evalX_X : evalX (X : PowerSeries K) = (X : K) := by
  ext m
  rw [evalX_coeff, coeff_X]
  cases m with
  | zero => simp [coeff_X]
  | succ k =>
      rw [Finset.sum_eq_single 1]
      · simp [coeff_X, coeff_one]
      · intro n _ hn; simp [coeff_X, hn]
      · intro h; exact absurd (mem_range.mpr (by omega : 1 < k + 2)) h

private theorem coeff_X_pow_mul_eq (n m : ℕ) (f : K) :
    coeff m (X ^ n * f) = if n ≤ m then coeff (m - n) f else 0 := by
  induction n generalizing m with
  | zero => simp
  | succ n ih =>
      rw [pow_succ', mul_assoc]
      cases m with
      | zero => simp [coeff_zero_eq_constantCoeff]
      | succ k =>
          rw [coeff_succ_X_mul, ih k]
          simp only [Nat.succ_le_succ_iff, Nat.succ_sub_succ_eq_sub]

private theorem evalX_L_t : evalX L_t = nameLog := by
  ext m
  rw [evalX_coeff, nameLog, coeff_mk, Finset.sum_range_succ']
  simp only [L_t, coeff_mk, ↓reduceIte, map_zero, add_zero]
  refine Finset.sum_bij (fun i _ => i + 1) ?_ ?_ ?_ ?_
  · intro i hi; rw [mem_range] at hi; rw [mem_Icc]; omega
  · intro i₁ _ i₂ _ h; omega
  · intro n hn; rw [mem_Icc] at hn; exact ⟨n - 1, by rw [mem_range]; omega, by omega⟩
  · intro i hi
    rw [mem_range] at hi
    simp only [Nat.succ_ne_zero, ↓reduceIte, coeff_C_mul]
    rw [coeff_X_pow_mul_eq (i + 1) m, if_pos (by omega)]
    rfl

private theorem evalX_expK_L_t : evalX (expK L_t) = nameGF := by
  have hL0 : constantCoeff L_t = 0 := by simp [L_t]
  have hname0 : constantCoeff nameLog = 0 := by
    rw [← coeff_zero_eq_constantCoeff, nameLog, coeff_mk]
    simp
  have hsubst : HasSubst nameLog := .of_constantCoeff_zero' hname0
  ext m
  rw [evalX_coeff]
  have hLHS :
      ∑ n ∈ range (m + 1), coeff (m - n) (coeff n (expK L_t)) =
      ∑ j ∈ range (m + 1), (j.factorial : ℚ)⁻¹ * coeff m (nameLog ^ j) := by
    have hpad : ∀ n ∈ range (m + 1),
        coeff n (expK L_t) = ∑ j ∈ range (m + 1), C ((j.factorial : ℚ)⁻¹) * coeff n (L_t ^ j) := by
      intro n hn
      rw [mem_range] at hn
      rw [expK, coeff_mk]
      apply Finset.sum_subset (Finset.range_mono (by omega))
      intro j hj hnot
      rw [mem_range] at hj hnot
      rw [coeff_pow_eq_zero_of_lt hL0 (by omega), mul_zero]
    rw [Finset.sum_congr rfl (fun n hn => by rw [hpad n hn, map_sum]), Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    have hev : coeff m (nameLog ^ j) = ∑ n ∈ range (m + 1), coeff (m - n) (coeff n (L_t ^ j)) := by
      rw [← evalX_L_t, ← map_pow, evalX_coeff]
    rw [hev, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n _
    rw [coeff_C_mul]
  rw [hLHS]
  change _ = MvPowerSeries.coeff (Finsupp.single () m) (subst nameLog (exp ℚ))
  rw [PowerSeries.coeff_subst hsubst]
  rw [finsum_eq_sum_of_support_subset _ (s := range (m + 1))]
  · apply Finset.sum_congr rfl
    intro j _
    change (j.factorial : ℚ)⁻¹ * coeff m (nameLog ^ j) =
      coeff j (exp ℚ) • coeff m (nameLog ^ j)
    simp [PowerSeries.coeff_exp, smul_eq_mul]
  · intro j hj
    simp only [Function.mem_support, ne_eq] at hj
    rw [mem_coe, mem_range]
    by_contra hge
    push Not at hge
    have hz : MvPowerSeries.coeff (Finsupp.single () m) (nameLog ^ j) = 0 :=
      coeff_pow_eq_zero_of_lt hname0 (by omega)
    exact hj (by rw [hz, smul_zero])

private theorem one_sub_X_mul_inv : (1 - X : K) * (1 - X)⁻¹ = 1 :=
  PowerSeries.mul_inv_cancel _ (by simp)

private theorem evalX_R_t : evalX R_t = (1 - X)⁻¹ ^ 2 * R := by
  have h1X := one_sub_X_mul_inv
  have hmul : (1 - X) ^ 2 * evalX R_t = R := by
    simp only [R_t, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, evalX_C, evalX_X, tK, R]
    have h1X_X : (1 - X : K) * (X * (1 - X)⁻¹) = X := by linear_combination X * h1X
    have h1X_sq : (1 - X : K) ^ 2 * (X * (1 - X)⁻¹) ^ 2 = X ^ 2 := by
      rw [← mul_pow, h1X_X]
    linear_combination (-2 * X * (1 - X) - 2 * X ^ 2 * (1 - X)) * h1X_X + X ^ 2 * h1X_sq
  calc evalX R_t = (1 - X)⁻¹ ^ 2 * ((1 - X) ^ 2 * evalX R_t) := by
        rw [← mul_assoc, ← mul_pow, mul_comm (1 - X)⁻¹, h1X, one_pow, one_mul]
    _ = (1 - X)⁻¹ ^ 2 * R := by rw [hmul]

private theorem sq_unique {f g : K} (hsq : f ^ 2 = g ^ 2)
    (hf : constantCoeff f = 1) (hg : constantCoeff g = 1) : f = g := by
  have hprod : (f + g) * (f - g) = 0 := by linear_combination hsq
  have hunit : IsUnit (f + g) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp [hf, hg]
  exact sub_eq_zero.mp (hunit.mul_right_eq_zero.mp hprod)

private theorem evalX_S_t : evalX S_t = (1 - X)⁻¹ * S := by
  apply sq_unique
  · rw [← map_pow, S_t_sq, evalX_R_t, mul_pow, S_sq]
  · rw [← coeff_zero_eq_constantCoeff, evalX_coeff]
    simp [S_t, R_t, H_t, P_t, coeff_zero_eq_constantCoeff]
  · have hS0 : constantCoeff S = 1 := by
      have u : HasSubst (R - 1) := .of_constantCoeff_zero' (by simp [R])
      change MvPowerSeries.constantCoeff (subst (R - 1) (binomialSeries ℚ (1 / 2 : ℚ))) = 1
      rw [PowerSeries.constantCoeff_subst u]
      rw [finsum_eq_single _ 0]
      · simp [PowerSeries.binomialSeries]
      · intro d hd
        have hR0 : constantCoeff (R - 1) = 0 := by simp [R]
        have hz : MvPowerSeries.constantCoeff ((R - 1) ^ d) = 0 := by
          change constantCoeff ((R - 1) ^ d) = 0
          rw [map_pow, hR0, zero_pow hd]
        rw [hz, smul_zero]
    have hinv0 : constantCoeff ((1 - X : K)⁻¹) = 1 := by
      have h0 := congrArg constantCoeff one_sub_X_mul_inv
      simp only [map_mul, map_sub, map_one, constantCoeff_X, sub_zero, one_mul] at h0
      exact h0
    simp [hS0, hinv0]

/-! ### Section 6: Bridge `aName = a`, Gutkovskiy's equation, and initial values -/

private theorem two_X3_mul_nameGF : 2 * X ^ 3 * nameGF = 1 - 2 * X - S := by
  have h := congrArg evalX Q_t_eq
  simp only [Q_t, map_sub, map_mul, map_pow, map_one, map_ofNat, evalX_C, evalX_X,
    evalX_S_t, evalX_expK_L_t, tK] at h
  have h1X := one_sub_X_mul_inv
  have hmul := congrArg ((1 - X) * ·) h
  linear_combination -hmul - (2 * X ^ 3 * nameGF + X ^ 2 + S) * h1X

private theorem aName_eq_a (n : ℕ) : aName n = a n := by
  unfold aName a
  rw [← two_X3_mul_nameGF]
  have h2 : (2 * X ^ 3 * nameGF) * (2 : PowerSeries ℚ)⁻¹ = X ^ 3 * nameGF := by
    have hinv : (2 : PowerSeries ℚ) * (2 : PowerSeries ℚ)⁻¹ = 1 :=
      PowerSeries.mul_inv_cancel _ (by rw [map_ofNat]; norm_num)
    calc (2 * X ^ 3 * nameGF) * (2 : PowerSeries ℚ)⁻¹
        = (2 * (2 : PowerSeries ℚ)⁻¹) * (X ^ 3 * nameGF) := by ring
      _ = X ^ 3 * nameGF := by rw [hinv, one_mul]
  rw [h2, coeff_X_pow_mul_eq]
  simp

private theorem name_rec : ∀ n : ℕ, 4 ≤ n →
    ((n : ℚ) + 3) * aName n + (-4 * (n : ℚ) - 6) * aName (n - 1) + (4 * (n : ℚ)) * aName (n - 2)
      + (-4 * (n : ℚ) + 6) * aName (n - 3) + (4 * (n : ℚ) - 12) * aName (n - 4) = 0 := by
  intro n hn
  simp_rw [aName_eq_a]
  exact parent_rec n hn

private theorem gutkovskiy_eq :
    (1 - 2 * X) * nameGF = 1 - X + X ^ 3 * nameGF ^ 2 := by
  have h1 : S = 1 - 2 * X - 2 * X ^ 3 * nameGF := by
    linear_combination two_X3_mul_nameGF
  have h2 : (1 - 2 * X - 2 * X ^ 3 * nameGF) ^ 2 = R := by
    rw [← h1, S_sq]
  have h3 : 4 * X ^ 3 * ((1 - 2 * X) * nameGF - (1 - X + X ^ 3 * nameGF ^ 2)) = 0 := by
    unfold R at h2
    linear_combination -h2
  ext n
  have hc := congrArg (coeff (n + 3)) h3
  rw [show 4 * X ^ 3 * ((1 - 2 * X) * nameGF - (1 - X + X ^ 3 * nameGF ^ 2)) =
      C (4 : ℚ) * (X ^ 3 * ((1 - 2 * X) * nameGF - (1 - X + X ^ 3 * nameGF ^ 2))) by
      simp [map_ofNat]; ring,
    coeff_C_mul, coeff_X_pow_mul_eq] at hc
  simp only [Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel, map_zero, map_sub] at hc
  linarith

private theorem aName_init :
    aName 0 = 1 ∧ aName 1 = 1 ∧ aName 2 = 2 ∧ aName 3 = 5 ∧ aName 4 = 12 ∧
      aName 5 = 29 ∧ aName 6 = 72 ∧ aName 7 = 182 ∧ aName 8 = 466 := by
  have hstep : ∀ n : ℕ,
      aName n = (if n = 0 then 1 else 0) - (if n = 1 then 1 else 0)
        + (if n = 0 then 0 else 2 * aName (n - 1))
        + (if 3 ≤ n then ∑ p ∈ antidiagonal (n - 3), aName p.1 * aName p.2 else 0) := by
    intro n
    have h := congrArg (coeff n) gutkovskiy_eq
    have hLHS : coeff n ((1 - 2 * X) * nameGF) =
        aName n - (if n = 0 then 0 else 2 * aName (n - 1)) := by
      rw [sub_mul, one_mul, map_sub, show (2 : PowerSeries ℚ) * X * nameGF =
          C (2 : ℚ) * (X * nameGF) by simp [map_ofNat]; ring, coeff_C_mul]
      cases n with
      | zero => simp [aName, coeff_zero_eq_constantCoeff]
      | succ k => simp [aName, coeff_succ_X_mul]
    have hRHS : coeff n (1 - X + X ^ 3 * nameGF ^ 2) =
        (if n = 0 then 1 else 0) - (if n = 1 then 1 else 0) +
        (if 3 ≤ n then ∑ p ∈ antidiagonal (n - 3), aName p.1 * aName p.2 else 0) := by
      rw [map_add, map_sub, coeff_one, coeff_X, coeff_X_pow_mul_eq]
      congr 1
      split_ifs
      · rw [sq, coeff_mul]; rfl
      · rfl
    rw [hLHS, hRHS] at h
    linarith
  have h0 : aName 0 = 1 := by simpa using hstep 0
  have h1 : aName 1 = 1 := by have := hstep 1; simp [h0] at this; linarith
  have h2 : aName 2 = 2 := by have := hstep 2; simp [h1] at this; linarith
  have h3 : aName 3 = 5 := by
    have := hstep 3
    simp [h0, h2] at this
    linarith
  have h4 : aName 4 = 12 := by
    have := hstep 4
    simp [Finset.Nat.sum_antidiagonal_succ, h0, h1, h3] at this
    linarith
  have h5 : aName 5 = 29 := by
    have := hstep 5
    simp [Finset.Nat.sum_antidiagonal_succ, h0, h1, h2, h4] at this
    linarith
  have h6 : aName 6 = 72 := by
    have := hstep 6
    simp [Finset.Nat.sum_antidiagonal_succ, h0, h1, h2, h3, h5] at this
    linarith
  have h7 : aName 7 = 182 := by
    have := hstep 7
    simp [Finset.Nat.sum_antidiagonal_succ, h0, h1, h2, h3, h4, h6] at this
    linarith
  have h8 : aName 8 = 466 := by
    have := hstep 8
    simp [Finset.Nat.sum_antidiagonal_succ, h0, h1, h2, h3, h4, h5, h7] at this
    linarith
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩

end OMA.S_oeis_a217333_c2_Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a217333_c2.main :=
  ⟨OMA.S_oeis_a217333_c2_Proof.parent_rec,
   OMA.S_oeis_a217333_c2_Proof.aName_eq_a,
   OMA.S_oeis_a217333_c2_Proof.name_rec,
   OMA.S_oeis_a217333_c2_Proof.gutkovskiy_eq,
   OMA.S_oeis_a217333_c2_Proof.aName_init⟩
