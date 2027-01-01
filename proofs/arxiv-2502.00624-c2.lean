import OMAStatements.S_arxiv_2502_00624_c2
import Mathlib

namespace Z5B
open OMA.S_arxiv_2502_00624_c2 PowerSeries

/-- Delannoy numbers. -/
def D (j n : ℕ) : ℚ := ∑ k ∈ Finset.range (j + 1), (j.choose k : ℚ) * n.choose k * 2 ^ k

lemma D_ext (j n : ℕ) (N : ℕ) (h : j ≤ N) :
    D j n = ∑ k ∈ Finset.range (N + 1), (j.choose k : ℚ) * n.choose k * 2 ^ k := by
  unfold D
  rw [← Finset.sum_range_add_sum_Ico _ (show j + 1 ≤ N + 1 by omega)]
  rw [Finset.sum_eq_zero (s := Finset.Ico _ _), add_zero]
  intro k hk
  rw [Nat.choose_eq_zero_of_lt (by simp at hk; omega)]; simp

lemma D_rec (j n : ℕ) : D (j + 1) (n + 1) - D j (n + 1) = D (j + 1) n + D j n := by
  rw [D_ext j (n + 1) (j + 1) (by omega), D_ext j n (j + 1) (by omega)]
  unfold D
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  rw [Finset.sum_range_succ']
  set s : ℕ → ℚ := fun k => (j.choose k : ℚ) * n.choose k * 2 ^ k with hs
  rw [Finset.sum_congr rfl (g := fun k => 2 * (s k - s (k + 1))) (fun k _ => by
    simp only [hs, Nat.choose_succ_succ', Nat.cast_add, pow_succ]; ring)]
  rw [← Finset.mul_sum, Finset.sum_range_sub']
  simp [hs]
  norm_num


noncomputable def I : PowerSeries ℚ := ((exp ℚ) + 1)⁻¹

lemma hI : ((exp ℚ) + 1) * I = 1 := PowerSeries.mul_inv_cancel _ (by norm_num)

lemma hTE : T * ((exp ℚ) + 1) = (exp ℚ) - 1 := by
  rw [T, mul_assoc, mul_comm _ ((exp ℚ) + 1), ← I, hI, mul_one]

lemma hA : (1 - T) * ((exp ℚ) + 1) = 2 := by linear_combination -hTE

lemma hB : (1 + T) * ((exp ℚ) + 1) = 2 * (exp ℚ) := by linear_combination hTE

lemma hT0 : constantCoeff T = 0 := by simp [T]

noncomputable def S (N n : ℕ) : PowerSeries ℚ := ∑ j ∈ Finset.range (N + 1), C (D j n) * T ^ j

lemma D0 (n : ℕ) : D 0 n = 1 := by simp [D]

lemma Dj0 (j : ℕ) : D j 0 = 1 := by
  unfold D; rw [Finset.sum_range_succ']; simp

lemma step (N n : ℕ) :
    (1 - T) * S N (n + 1) = (1 + T) * S N n - C (D N (n + 1) + D N n) * T ^ (N + 1) := by
  have split (k : ℕ) : (1 - T) * S N k = C (D 0 k) + ∑ j ∈ Finset.range N, C (D (j + 1) k) * T ^ (j + 1) -
      (∑ j ∈ Finset.range N, C (D j k) * T ^ (j + 1) + C (D N k) * T ^ (N + 1)) := by
    rw [← Finset.sum_range_succ, show C (D 0 k) = C (D 0 k) * T ^ 0 by simp, add_comm,
      ← Finset.sum_range_succ' (fun j => C (D j k) * T ^ j), S, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have split' (k : ℕ) : (1 + T) * S N k = C (D 0 k) + ∑ j ∈ Finset.range N, C (D (j + 1) k) * T ^ (j + 1) +
      (∑ j ∈ Finset.range N, C (D j k) * T ^ (j + 1) + C (D N k) * T ^ (N + 1)) := by
    rw [← Finset.sum_range_succ, show C (D 0 k) = C (D 0 k) * T ^ 0 by simp, add_comm (C _ * _),
      ← Finset.sum_range_succ' (fun j => C (D j k) * T ^ j), S, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hrec : ∑ j ∈ Finset.range N, C (D (j + 1) (n + 1)) * T ^ (j + 1) =
      ∑ j ∈ Finset.range N, C (D j (n + 1)) * T ^ (j + 1) + ∑ j ∈ Finset.range N, C (D j n) * T ^ (j + 1) +
      ∑ j ∈ Finset.range N, C (D (j + 1) n) * T ^ (j + 1) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show D (j + 1) (n + 1) = D j (n + 1) + D j n + D (j + 1) n by linear_combination D_rec j n]
    simp only [map_add]; ring
  rw [split, split', hrec, D0, D0, map_add]; ring

lemma tower (N n : ℕ) : ∃ r, (1 - T) ^ (n + 1) * S N n = (1 + T) ^ n + T ^ (N + 1) * r := by
  induction n with
  | zero =>
    refine ⟨-1, ?_⟩
    have : S N 0 = ∑ j ∈ Finset.range (N + 1), T ^ j := by simp [S, Dj0]
    rw [this, zero_add, pow_one, mul_neg_geom_sum]; ring
  | succ n ih =>
    obtain ⟨r, hr⟩ := ih
    refine ⟨(1 + T) * r - (1 - T) ^ (n + 1) * C (D N (n + 1) + D N n), ?_⟩
    linear_combination (1 + T) * hr + (1 - T) ^ (n + 1) * step N n

noncomputable def c2 : PowerSeries ℚ := C (1 / 2 : ℚ)

lemma hc2 : c2 * 2 = 1 := by
  rw [c2, (map_ofNat C 2).symm, ← map_mul]; norm_num

lemma main_series (N n : ℕ) : ∃ w, c2 * (1 - T ^ 2) * S N n = (exp ℚ) ^ (n + 1) * I + T ^ (N + 1) * w := by
  obtain ⟨r, hr⟩ := tower N n
  have e1 : (c2 * 2) ^ (n + 1) = 1 := by rw [hc2, one_pow]
  have e1' : (c2 * 2) ^ n = 1 := by rw [hc2, one_pow]
  have e2 : ((1 - T) * ((exp ℚ) + 1)) ^ (n + 1) = 2 ^ (n + 1) := by rw [hA]
  have e3 : ((1 + T) * ((exp ℚ) + 1)) ^ n = (2 * (exp ℚ)) ^ n := by rw [hB]
  have key : S N n = c2 * ((exp ℚ) + 1) * (exp ℚ) ^ n + T ^ (N + 1) * (c2 ^ (n + 1) * ((exp ℚ) + 1) ^ (n + 1) * r) := by
    calc S N n = (c2 * 2) ^ (n + 1) * S N n := by rw [e1, one_mul]
      _ = c2 ^ (n + 1) * ((1 - T) * ((exp ℚ) + 1)) ^ (n + 1) * S N n := by rw [e2]; ring
      _ = c2 ^ (n + 1) * ((exp ℚ) + 1) ^ (n + 1) * ((1 - T) ^ (n + 1) * S N n) := by rw [mul_pow]; ring
      _ = c2 ^ (n + 1) * ((exp ℚ) + 1) ^ (n + 1) * ((1 + T) ^ n + T ^ (N + 1) * r) := by rw [hr]
      _ = c2 ^ (n + 1) * ((exp ℚ) + 1) * ((1 + T) * ((exp ℚ) + 1)) ^ n +
          T ^ (N + 1) * (c2 ^ (n + 1) * ((exp ℚ) + 1) ^ (n + 1) * r) := by rw [mul_pow]; ring
      _ = (c2 * 2) ^ n * (c2 * ((exp ℚ) + 1) * (exp ℚ) ^ n) +
          T ^ (N + 1) * (c2 ^ (n + 1) * ((exp ℚ) + 1) ^ (n + 1) * r) := by rw [e3]; simp only [mul_pow]; ring
      _ = _ := by rw [e1', one_mul]
  refine ⟨c2 * (1 - T ^ 2) * (c2 ^ (n + 1) * ((exp ℚ) + 1) ^ (n + 1) * r), ?_⟩
  rw [key]
  linear_combination (c2 ^ 2 * (1 + T) * (exp ℚ) ^ n) * hA + (c2 * (1 + T) * (exp ℚ) ^ n + (exp ℚ) ^ (n + 1) * I) * hc2 -
    (c2 * (1 + T) * (exp ℚ) ^ n) * hI + (c2 * (exp ℚ) ^ n * I) * hB

lemma coeff_T_pow (m : ℕ) (w : PowerSeries ℚ) : coeff m (T ^ (m + 1) * w) = 0 := by
  obtain ⟨U, hU⟩ := (X_dvd_iff).2 hT0
  rw [hU, mul_pow, mul_assoc, coeff_X_pow_mul']; simp

lemma bern (y : ℚ) : (mk fun k => Polynomial.aeval y ((1 / k.factorial : ℚ) • Polynomial.bernoulli k)) * ((exp ℚ) - 1) =
    X * rescale y (exp ℚ) := Polynomial.bernoulli_generating_function y

lemma F_series (m n : ℕ) : F m n = m.factorial * coeff m ((exp ℚ) ^ (n + 1) * I) := by
  set By : ℚ → PowerSeries ℚ := fun y => mk fun k => Polynomial.aeval y ((1 / k.factorial : ℚ) • Polynomial.bernoulli k)
  have hy (y : ℚ) : rescale 2 (By y) * ((exp ℚ) ^ 2 - 1) = C 2 * X * rescale (y * 2) (exp ℚ) := by
    have := congrArg (rescale (2 : ℚ)) (bern y)
    rw [map_mul, map_sub, map_one, map_mul, rescale_X, rescale_rescale] at this
    rw [show (exp ℚ) ^ 2 = rescale (2 : ℚ) (exp ℚ) by rw [exp_pow_eq_rescale_exp]; norm_num]
    exact this
  have h1 := hy (((n : ℚ) + 1) / 2)
  have h2 := hy (((n : ℚ) + 2) / 2)
  rw [show ((n : ℚ) + 1) / 2 * 2 = ((n + 1 : ℕ) : ℚ) by push_cast; ring, ← exp_pow_eq_rescale_exp] at h1
  rw [show ((n : ℚ) + 2) / 2 * 2 = ((n + 2 : ℕ) : ℚ) by push_cast; ring, ← exp_pow_eq_rescale_exp] at h2
  set Δ := rescale 2 (By (((n : ℚ) + 2) / 2)) - rescale 2 (By (((n : ℚ) + 1) / 2))
  have h3 : (Δ * ((exp ℚ) + 1) - C 2 * X * (exp ℚ) ^ (n + 1)) * ((exp ℚ) - 1) = 0 := by linear_combination h2 - h1
  have hne : (exp ℚ) - 1 ≠ 0 := by
    intro h; have := congrArg (coeff 1) h; simp at this
  have h4 : Δ * ((exp ℚ) + 1) = C 2 * X * (exp ℚ) ^ (n + 1) := sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_right hne)
  have h5 : Δ = C 2 * (X * ((exp ℚ) ^ (n + 1) * I)) := by linear_combination I * h4 - Δ * hI
  have h6 := congrArg (coeff (m + 1)) h5
  rw [coeff_C_mul, coeff_succ_X_mul] at h6
  simp only [Δ, By, map_sub, coeff_rescale, coeff_mk, map_smul, Polynomial.coe_aeval_eq_eval, smul_eq_mul] at h6
  rw [F]
  have hf : ((m + 1).factorial : ℚ) = (m + 1) * m.factorial := by push_cast [Nat.factorial_succ]; ring
  rw [hf] at h6
  have hm : (m.factorial : ℚ) ≠ 0 := by positivity
  field_simp at h6 ⊢
  rw [pow_succ] at h6
  push_cast at h6 ⊢
  linear_combination h6 / 2

end Z5B

open Z5B OMA.S_arxiv_2502_00624_c2 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_arxiv_2502_00624_c2.main := by
  intro m n
  obtain ⟨w, hw⟩ := main_series m n
  have hc := congrArg (coeff m) hw
  rw [map_add, coeff_T_pow, add_zero] at hc
  rw [F_series, ← hc, S, Finset.mul_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [a, G, smul_eq_C_mul, ← c2, show c2 * (1 - T ^ 2) * (C (D j n) * T ^ j) =
    C (D j n) * (c2 * ((1 - T ^ 2) * T ^ j)) by ring, coeff_C_mul]
  have : (j.factorial : ℚ) ≠ 0 := by positivity
  unfold D
  field_simp
