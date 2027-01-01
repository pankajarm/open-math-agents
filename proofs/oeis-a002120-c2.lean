import OMAStatements.S_oeis_a002120_c2
import Mathlib

namespace WG2120
open OMA.S_oeis_a002120_c2 PowerSeries

noncomputable def P : PowerSeries ℚ := PowerSeries.mk fun n => if n.Prime then 1 else 0

lemma coeff_P (k : ℕ) : ∀ n, coeff n (P ^ k) = (primeTuples k n : ℚ) := by
  induction k with
  | zero =>
    intro n
    rcases n with _ | n
    · simp [primeTuples]
    · simp [primeTuples, PowerSeries.coeff_one]
  | succ k ih =>
    intro n
    have h : primeTuples (k+1) n = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
        (if p.1.Prime then 1 else 0) * primeTuples k p.2 := by
      unfold primeTuples
      simp only [Finset.card_filter]
      have : Finset.Nat.antidiagonalTuple (k+1) n = (Finset.HasAntidiagonal.antidiagonal n).biUnion fun ni =>
          (Finset.Nat.antidiagonalTuple k ni.2).image (Fin.cons ni.1) := by
        ext f
        simp only [Finset.Nat.mem_antidiagonalTuple, Finset.mem_biUnion, Finset.HasAntidiagonal.mem_antidiagonal,
          Finset.mem_image, Fin.sum_univ_succ]
        constructor
        · intro h
          exact ⟨(f 0, ∑ i, f (Fin.succ i)), h, Fin.tail f, rfl, Fin.cons_self_tail f⟩
        · rintro ⟨p, hp, g, hg, rfl⟩
          simpa [hg] using hp
      rw [this, Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_image (fun x _ y _ h => (Fin.cons_right_injective (α := fun _ => ℕ) p.1) h),
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun g _ => ?_
        simp only [Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ]
        split_ifs <;> simp_all
      · intro p hp q hq hpq
        simp only [Function.onFun, Finset.disjoint_left, Finset.mem_image]
        rintro f ⟨g, hg, rfl⟩ ⟨g', hg', h⟩
        apply hpq
        have h0 := congrFun h 0
        simp only [Fin.cons_zero] at h0
        simp only [Finset.mem_coe, Finset.HasAntidiagonal.mem_antidiagonal] at hp hq
        ext <;> omega
    rw [pow_succ', coeff_mul, h]
    push_cast
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [ih, P, coeff_mk]

lemma jov {a : ℕ → ℤ} (h : IsA002120 a) : ∀ n : ℕ, 1 ≤ n → a n = (-1 : ℤ) ^ (n + 1) * n * primeInd n
        + ∑ k ∈ Finset.Icc 1 (n - 1), (-1 : ℤ) ^ (n - k + 1) * primeInd (n - k) * a k := by
  obtain ⟨h1, h2, h3⟩ := h
  intro n hn
  rcases (by omega : n = 1 ∨ n = 2 ∨ 2 < n) with rfl | rfl | h
  · simp [h1, primeInd, Nat.not_prime_one]
  · simp [h2, h1, primeInd, Nat.prime_two]
  have e := h3 n h
  have s : ∑ k ∈ Finset.Icc 1 (n - 1), (-1 : ℤ) ^ (n - k + 1) * primeInd (n - k) * a k
      = ∑ q ∈ Finset.Icc 1 (n-1), (-1 : ℤ) ^ (q + 1) * primeInd q * a (n - q) := by
    refine Finset.sum_bij' (fun k _ => n - k) (fun k _ => n - k) ?_ ?_ ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_Icc] at *; omega
    · intro k hk; simp only [Finset.mem_Icc] at *; omega
    · intro k hk; simp only [Finset.mem_Icc] at *; omega
    · intro k hk; simp only [Finset.mem_Icc] at *; omega
    · intro k hk
      simp only [Finset.mem_Icc] at hk
      rw [show n - (n - k) = k by omega]
  have t : ∑ q ∈ Finset.Icc 1 (n-1), (-1 : ℤ) ^ (q + 1) * primeInd q * a (n - q)
      = (∑ q ∈ (Finset.range n).filter (fun q => q.Prime ∧ q ≠ 2), a (n - q)) - a (n-2) := by
    rw [← Finset.add_sum_erase _ _ (show 2 ∈ Finset.Icc 1 (n-1) by simp; omega)]
    have : ∑ q ∈ (Finset.Icc 1 (n-1)).erase 2, (-1 : ℤ) ^ (q + 1) * primeInd q * a (n - q)
       = ∑ q ∈ (Finset.range n).filter (fun q => q.Prime ∧ q ≠ 2), a (n - q) := by
      symm
      apply Finset.sum_subset_zero_on_sdiff
      · intro q hq
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_erase, Finset.mem_Icc] at *
        have := hq.2.1.pos
        omega
      · intro q hq
        simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_range, Finset.mem_erase, Finset.mem_Icc] at hq
        have : ¬ q.Prime := fun hp => hq.2 ⟨by omega, hp, hq.1.1⟩
        simp [primeInd, this]
      · intro q hq
        simp only [Finset.mem_filter] at hq
        have := (hq.2.1.odd_of_ne_two hq.2.2).add_one.neg_one_pow (α := ℤ)
        simp [primeInd, hq.2.1, this]
    rw [this]
    simp [primeInd, Nat.prime_two]
    ring
  rw [s, t]
  unfold primeInd
  split_ifs at e ⊢ <;> linarith

noncomputable def B (a : ℕ → ℤ) : PowerSeries ℚ := PowerSeries.mk fun n => if n = 0 then 0 else (-1) ^ n * (a n : ℚ)

lemma B_eq {a : ℕ → ℤ} (h : IsA002120 a) : B a * (1 + P) = - (X * d⁄dX ℚ P) := by
  ext n
  rw [mul_add, mul_one, map_add, map_neg, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rcases n with _ | n
  · simp [B, P]
  have j := jov h (n+1) (by omega)
  rw [coeff_succ_X_mul, coeff_derivative, Finset.sum_range_succ, Finset.sum_range_succ']
  have e : ∑ k ∈ Finset.Icc 1 (n + 1 - 1), (-1 : ℤ) ^ (n + 1 - k + 1) * primeInd (n + 1 - k) * a k
     = ∑ k ∈ Finset.range n, (-1 : ℤ) ^ (n + 1 - (k+1) + 1) * primeInd (n + 1 - (k+1)) * a (k+1) := by
    rw [Finset.range_eq_Ico, Finset.sum_Ico_add' (fun k => (-1 : ℤ) ^ (n + 1 - k + 1) * primeInd (n + 1 - k) * a k) 0 n 1]
    rfl
  rw [e] at j
  have j' : (a (n+1) : ℚ) = (-1) ^ (n + 1 + 1) * (n+1) * (if (n+1).Prime then 1 else 0)
     + ∑ k ∈ Finset.range n, (-1 : ℚ) ^ (n + 1 - (k+1) + 1) * (if (n + 1 - (k+1)).Prime then 1 else 0) * a (k+1) := by
    rw [j]; unfold primeInd; push_cast; rfl
  simp only [B, P, coeff_mk]
  rw [if_neg (by omega), j', mul_add, Finset.mul_sum]
  have z : ∀ k ∈ Finset.range n, (-1 : ℚ) ^ (n+1) * ((-1 : ℚ) ^ (n + 1 - (k+1) + 1) * (if (n + 1 - (k+1)).Prime then 1 else 0) * a (k+1))
     = - ((if k + 1 = 0 then 0 else (-1) ^ (k+1) * (a (k+1) : ℚ)) * (if (n + 1 - (k+1)).Prime then 1 else 0)) := by
    intro k hk
    have hk := Finset.mem_range.1 hk
    obtain ⟨d, rfl⟩ : ∃ d, n = k + d := ⟨n - k, by omega⟩
    rw [show k + d + 1 - (k+1) = d by omega, if_neg (Nat.succ_ne_zero k)]
    have : (-1 : ℚ) ^ (k+d+1) * (-1) ^ (d+1) = - (-1)^(k+1) := by
      rw [← pow_add, show k+d+1+(d+1) = (k+1) + 1 + 2*d by ring, pow_add, pow_mul]; simp [pow_succ]
    linear_combination (a (k+1) : ℚ) * (if d.Prime then 1 else 0) * this
  rw [Finset.sum_congr rfl z, Finset.sum_neg_distrib]
  have w : (-1 : ℚ) ^ (n+1) * (-1) ^ (n+1+1) = -1 := by
    rw [← pow_add, show n+1+(n+1+1) = 2*(n+1)+1 by ring, pow_succ, pow_mul]; simp
  have y : ¬ Nat.Prime 0 := Nat.not_prime_zero
  simp only [if_true, Nat.sub_self, y, if_false, zero_mul, mul_zero, add_zero]
  linear_combination ((n:ℚ)+1) * (if (n+1).Prime then 1 else 0) * w

noncomputable def L (N : ℕ) : PowerSeries ℚ := ∑ k ∈ Finset.range N, C ((-1 : ℚ) ^ (k+1) / ((k:ℚ)+1)) * P ^ (k+1)

lemma L_eq (N : ℕ) : X * d⁄dX ℚ (L N) * (1 + P) = - (X * d⁄dX ℚ P) * (1 - (-P)^N) := by
  have : d⁄dX ℚ (L N) = - d⁄dX ℚ P * ∑ k ∈ Finset.range N, (-P) ^ k := by
    rw [L, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Derivation.leibniz, Derivation.leibniz_pow, derivative_C]
    have : (C ((-1 : ℚ) ^ (k+1) / ((k:ℚ)+1))) * ((k+1 : ℕ) : PowerSeries ℚ) = (-1) ^ (k+1) := by
      have : ((k+1 : ℕ) : PowerSeries ℚ) = C ((k:ℚ)+1) := by simp
      rw [this, ← map_mul, div_mul_cancel₀ _ (by positivity)]
      simp
    simp only [nsmul_eq_mul, smul_eq_mul, mul_zero, add_zero, Nat.add_sub_cancel]
    rw [neg_pow P k]
    linear_combination P ^ k * d⁄dX ℚ P * this
  have g := mul_neg_geom_sum (-P) N
  rw [this]
  linear_combination (- X * d⁄dX ℚ P) * g

lemma closed {a : ℕ → ℤ} (h : IsA002120 a) (n : ℕ) (hn : 1 ≤ n) :
      (a n : ℚ) = n * ∑ k ∈ Finset.Icc 1 n, (-1 : ℚ) ^ (n + k) * (primeTuples k n : ℚ) / k := by
  have hB := B_eq h
  have hL := L_eq n
  have hP : (X : PowerSeries ℚ) ∣ P := by
    rw [X_dvd_iff]; simp [P, Nat.not_prime_zero]
  have hd : (X : PowerSeries ℚ) ^ (n+1) ∣ (B a - X * d⁄dX ℚ (L n)) * (1 + P) := by
    have : (B a - X * d⁄dX ℚ (L n)) * (1 + P) = X * (- P) ^ n * (- d⁄dX ℚ P) := by
      have hB' : B a * (1 + P) = - (X * d⁄dX ℚ P) := hB
      linear_combination hB' - hL
    rw [this, pow_succ']
    exact Dvd.dvd.mul_right (mul_dvd_mul_left _ (pow_dvd_pow_of_dvd (hP.neg_right) n)) _
  have hu : IsUnit (1 + P) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    have : constantCoeff P = 0 := X_dvd_iff.1 hP
    simp [this]
  have hd' := (hu.dvd_mul_right).1 hd
  have hc := (X_pow_dvd_iff.1 hd') n (by omega)
  rw [map_sub, sub_eq_zero] at hc
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n-1, by omega⟩
  rw [coeff_succ_X_mul, coeff_derivative, L, map_sum] at hc
  simp only [B, coeff_mk, coeff_C_mul, coeff_P] at hc
  rw [if_neg (by omega)] at hc
  have sq : (-1 : ℚ) ^ (m+1) * (-1) ^ (m+1) = 1 := by rw [← mul_pow]; simp
  have : (a (m+1) : ℚ) = (-1) ^ (m+1) * ((-1) ^ (m+1) * (a (m+1) : ℚ)) := by rw [← mul_assoc, sq, one_mul]
  rw [this, hc, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
  rw [show Finset.Icc 1 (m+1) = Finset.Ico (0+1) (m+1+1) from rfl,
    ← Finset.sum_Ico_add' (fun k => ((m+1:ℕ):ℚ) * ((-1 : ℚ) ^ (m+1 + k) * (primeTuples k (m+1) : ℚ) / k)) 0 (m+1) 1,
    ← Finset.range_eq_Ico]
  refine Finset.sum_congr rfl fun k _ => ?_
  push_cast
  rw [pow_add]
  ring

lemma vals {a : ℕ → ℤ} (h : IsA002120 a) :
    (a 3 = 3 ∧ a 4 = 2 ∧ a 5 = 0 ∧ a 6 = 1 ∧ a 7 = 7 ∧ a 8 = 2 ∧ a 9 = -6 ∧ a 10 = 8 ∧ a 11 = 22 ∧ a 12 = -7) := by
  obtain ⟨h1, h2, h3⟩ := h
  have e3 := h3 3 (by norm_num)
  have e4 := h3 4 (by norm_num)
  have e5 := h3 5 (by norm_num)
  have e6 := h3 6 (by norm_num)
  have e7 := h3 7 (by norm_num)
  have e8 := h3 8 (by norm_num)
  have e9 := h3 9 (by norm_num)
  have e10 := h3 10 (by norm_num)
  have e11 := h3 11 (by norm_num)
  have e12 := h3 12 (by norm_num)
  norm_num [Finset.sum_filter, Finset.sum_range_succ] at e3 e4 e5 e6 e7 e8 e9 e10 e11 e12
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

end WG2120

theorem OMA.solution : type_of% @OMA.S_oeis_a002120_c2.main :=
  fun _ h => ⟨WG2120.jov h, fun n hn => WG2120.closed h n hn, WG2120.vals h⟩
