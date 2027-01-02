import OMAStatements.S_oeis_a293129_c2
import Mathlib

/-!
Proof of the completing edition of A293129.
Part (i) is the proof of the former edition now on upstream main (proofs/oeis-a293129.lean,
merged proof PRs #89362 by @gitcommit90 and #417437 by @isavita), copied with its namespace
renamed. Parts (ii) and (iii) compute the coefficients of each summand of the name's two-sided
sum as a Laurent series, and show that the summands of index k ≥ 1 and -m ≤ -1 cancel pairwise
through the divisors of N - 1, which leaves 1/N for the full sum over k ≠ 0.
-/

namespace Q5P

open OMA.S_oeis_a293129_c2

theorem odd_dvd (d N : ℕ) (hodd : d % 2 = 1) (h : d ∣ 2 ^ N) : d = 1 :=
  Nat.Coprime.eq_one_of_dvd ((Nat.coprime_two_left.2 (Nat.odd_iff.2 hodd)).symm.pow_right N) h

theorem pos_zero (n m : ℕ) (hn : 1 ≤ n) (hm1 : 1 ≤ m) :
    positiveCoeff m (2 ^ (n + 1) + 1) = 0 := by
  have h2 : 1 < 2 ^ n := Nat.one_lt_two_pow (by omega)
  have h4 : 2 ^ (n + 1) = 2 ^ n * 2 := pow_succ 2 n
  obtain ⟨c, rfl⟩ : ∃ c, m = c + 1 := ⟨m - 1, by omega⟩
  unfold positiveCoeff
  refine div_eq_zero_iff.2 (Or.inl (Finset.sum_eq_zero ?_))
  intro k hk
  apply if_neg
  intro heq
  have hk' : k < 2 * (c + 1) + 1 := Finset.mem_range.1 hk
  have e2 : 2 * (c + 1) - 1 = 2 * c + 1 := by omega
  have hd : (2 * c + 1) ∣ 2 ^ (n + 1) := ⟨k + 1, by nlinarith [heq, e2]⟩
  have hc := odd_dvd (2 * c + 1) (n + 1) (by omega) hd
  have hc0 : c = 0 := by omega
  subst hc0
  omega

theorem neg_zero (n m : ℕ) (hm1 : 1 ≤ m) :
    negativeCoeff m (2 ^ (n + 1) + 1) = 0 := by
  obtain ⟨c, rfl⟩ : ∃ c, m = c + 1 := ⟨m - 1, by omega⟩
  unfold negativeCoeff
  refine div_eq_zero_iff.2 (Or.inl (Finset.sum_eq_zero ?_))
  intro k hk
  apply if_neg
  intro heq
  have hd : (2 * (c + 1) + 1) ∣ 2 ^ (n + 1) := ⟨2 * c + 1 + k, by nlinarith [heq]⟩
  have hc := odd_dvd (2 * (c + 1) + 1) (n + 1) (by omega) hd
  omega

end Q5P

namespace Q5A
open OMA.S_oeis_a293129_c2 PowerSeries Finset
noncomputable abbrev ι : PowerSeries ℚ →+* LaurentSeries ℚ := HahnSeries.ofPowerSeries ℤ ℚ

theorem x_eq : x = ι X := by simp [x]

theorem x_ne : x ≠ 0 := by simp [x]

theorem coeff_neg (s : PowerSeries ℚ) (N : ℤ) (hN : N < 0) : (ι s).coeff N = 0 := by
  rw [HahnSeries.ofPowerSeries_apply]
  apply HahnSeries.embDomain_of_notMem_range
  rintro ⟨k, hk⟩
  simp at hk
  omega

theorem pos_term (k : ℕ) : (x - x ^ (k : ℤ)) ^ (k : ℤ) = ι ((X - X ^ k) ^ k) := by
  simp only [zpow_natCast, x_eq, map_pow, map_sub]

theorem expand_id (m : ℕ) (hm : 1 ≤ m) :
    (expand (m+1) (by omega) (mk fun n => ((((m - 1) + n).choose (m - 1) : ℕ) : ℚ))) *
      (1 - X ^ (m + 1)) ^ m = 1 := by
  have h := mk_add_choose_mul_one_sub_pow_eq_one ℚ (m - 1)
  have h2 := congrArg (expand (m+1) (by omega)) h
  rw [map_mul, map_pow, map_sub, map_one, expand_X] at h2
  rwa [Nat.sub_add_cancel hm] at h2

theorem neg_term (m : ℕ) (hm : 1 ≤ m) :
    (x - x ^ (-(m : ℤ))) ^ (-(m : ℤ)) =
      ι (X ^ (m * m) * ((-1 : ℚ) ^ m • expand (m+1) (by omega)
        (mk fun n => ((((m - 1) + n).choose (m - 1) : ℕ) : ℚ)))) := by
  set G := expand (m+1) (by omega) (mk fun n => ((((m - 1) + n).choose (m - 1) : ℕ) : ℚ))
  have hG := expand_id m hm
  have key : x - x ^ (-(m : ℤ)) = (x ^ m)⁻¹ * (ι ((X ^ (m+1) - 1))) := by
    rw [zpow_neg, zpow_natCast, map_sub, map_pow, map_one, ← x_eq]
    field_simp [x_ne]
    ring
  rw [key, zpow_neg, zpow_natCast, mul_pow, mul_inv, inv_pow, inv_inv, ← map_pow]
  have hinv : (ι ((X ^ (m + 1) - 1) ^ m))⁻¹ = ι ((-1 : ℚ) ^ m • G) := by
    apply inv_eq_of_mul_eq_one_right
    rw [← map_mul, mul_comm]
    have : (-1 : ℚ) ^ m • G * (X ^ (m + 1) - 1) ^ m = 1 := by
      rw [smul_mul_assoc, show (X ^ (m + 1) - 1 : PowerSeries ℚ) = (-1 : ℚ) • (1 - X ^ (m+1)) by
        rw [neg_one_smul]; ring, smul_pow, mul_smul_comm, hG, smul_smul, ← mul_pow]
      simp
    rw [this, map_one]
  rw [hinv, map_mul, map_pow, ← x_eq, ← pow_mul]

theorem ratcast_eq (r : ℚ) : ((r : ℚ) : LaurentSeries ℚ) = ι (C r) := by
  simp
theorem div_cast (s : PowerSeries ℚ) (r : ℚ) (hr : r ≠ 0) :
    ι s / ((r : ℚ) : LaurentSeries ℚ) = ι (C r⁻¹ * s) := by
  rw [ratcast_eq, div_eq_mul_inv, map_mul, mul_comm]
  congr 1
  apply inv_eq_of_mul_eq_one_right
  rw [← map_mul, ← map_mul, mul_inv_cancel₀ hr, map_one, map_one]
def pc (k e : ℕ) : ℚ :=
  ∑ t ∈ range (k+1), if k + t*(k-1) = e then (-1:ℚ)^t * (k.choose t : ℚ) else 0
def nc (m e : ℕ) : ℚ :=
  ∑ t ∈ range (e+1), if m^2 + t*(m+1) = e then ((m+t-1).choose t : ℚ) else 0

theorem exp_eq (k t : ℕ) (ht : t ≤ k) : k * t + (k - t) = k + t * (k - 1) := by
  rcases k with _ | k
  · simp at ht; subst ht; simp
  · simp only [Nat.add_sub_cancel]
    have : t ≤ t * (k+1) := Nat.le_mul_of_pos_right t (by omega)
    rw [Nat.mul_comm (k+1) t]
    have h2 : t * (k + 1) = t * k + t := by ring
    omega

theorem coeff_pos (k e : ℕ) : coeff e ((X - X ^ k : PowerSeries ℚ) ^ k) = pc k e := by
  rw [show (X - X ^ k : PowerSeries ℚ) = -X ^ k + X by ring, add_pow, map_sum]
  unfold pc
  apply sum_congr rfl
  intro t ht
  have ht' : t ≤ k := by simp at ht; omega
  rw [show (-X ^ k : PowerSeries ℚ) ^ t * X ^ (k - t) * ((k.choose t : ℕ) : PowerSeries ℚ) =
      C ((-1 : ℚ) ^ t * (k.choose t : ℚ)) * X ^ (k * t + (k - t)) by
    rw [neg_pow, map_mul, map_pow, map_neg, map_one, map_natCast, pow_add, pow_mul]; ring]
  rw [coeff_C_mul_X_pow, exp_eq k t ht']
  by_cases h : k + t * (k - 1) = e
  · rw [if_pos h.symm, if_pos h]
  · rw [if_neg (fun h' => h h'.symm), if_neg h]

theorem coeff_negs (m e : ℕ) (hm : 1 ≤ m) :
    coeff e (X ^ (m * m) * ((-1 : ℚ) ^ m • expand (m+1) (by omega)
        (mk fun n => ((((m - 1) + n).choose (m - 1) : ℕ) : ℚ)))) = (-1 : ℚ) ^ m * nc m e := by
  rw [coeff_X_pow_mul', nc]
  by_cases hc : m * m ≤ e ∧ (m + 1) ∣ (e - m * m)
  · obtain ⟨h1, q, hq⟩ := hc
    rw [if_pos h1, coeff_smul, coeff_expand, if_pos ⟨q, hq⟩, hq,
      Nat.mul_div_cancel_left _ (by omega), coeff_mk, smul_eq_mul]
    congr 1
    rw [sum_eq_single q]
    · rw [if_pos (by rw [sq]; rw [mul_comm q]; omega), show m + q - 1 = m - 1 + q by omega,
        Nat.choose_symm_add]
    · intro t _ htq
      rw [if_neg]
      intro h
      apply htq
      have : t * (m+1) = q * (m+1) := by rw [sq] at h; rw [mul_comm q]; omega
      exact Nat.eq_of_mul_eq_mul_right (by omega) this
    · intro hq'
      exfalso; apply hq'
      simp only [mem_range]
      have : q ≤ (m+1) * q := Nat.le_mul_of_pos_left q (by omega)
      omega
  · have hz : ∑ t ∈ range (e+1), (if m^2 + t*(m+1) = e then ((m+t-1).choose t : ℚ) else 0) = 0 := by
      apply sum_eq_zero
      intro t _
      rw [if_neg]
      intro h
      apply hc
      rw [sq] at h
      exact ⟨by omega, ⟨t, by rw [Nat.mul_comm (m+1) t]; omega⟩⟩
    rw [hz, mul_zero]
    split_ifs with h1
    · rw [coeff_smul, coeff_expand, if_neg (fun h2 => hc ⟨h1, h2⟩), smul_zero]
    · rfl
def gpos (p : ℕ × ℕ) : ℚ := (-1:ℚ)^(p.2-1) * ((p.1+1).choose (p.2-1) : ℚ) / ((p.1:ℚ)+1)
def gneg (p : ℕ × ℕ) : ℚ :=
  if 2 ≤ p.2 then -((-1:ℚ)^(p.2-1) * (p.1.choose (p.2-2) : ℚ) / ((p.2:ℚ)-1)) else 0

theorem R1 (e R : ℕ) (he : 2 ≤ e) (hR : e + 1 ≤ R) :
    ∑ k ∈ range R, pc k e / k = ∑ p ∈ Nat.divisorsAntidiagonal (e - 1), gpos p := by
  have step1 : ∑ k ∈ range R, pc k e / k = ∑ x ∈ range R ×ˢ range R,
      (if x.1 + x.2*(x.1-1) = e then (-1:ℚ)^x.2 * (x.1.choose x.2 : ℚ) else 0) / x.1 := by
    rw [sum_product]
    apply sum_congr rfl
    intro k hk
    rw [pc, sum_div]
    apply sum_subset
    · intro t ht; simp at ht hk ⊢; omega
    · intro t _ ht
      simp at ht
      rw [Nat.choose_eq_zero_of_lt (by omega)]
      simp
  rw [step1]
  apply sum_bij_ne_zero (fun x _ _ => (x.1 - 1, x.2 + 1))
  · intro x hx h
    obtain ⟨k, t⟩ := x
    simp only at h ⊢
    have hc : k + t * (k - 1) = e := by
      by_contra hc; apply h; rw [if_neg hc, zero_div]
    rw [Nat.mem_divisorsAntidiagonal]
    refine ⟨?_, by omega⟩
    rcases k with _ | _ | c
    · simp at hc; omega
    · simp at hc; omega
    · simp only [Nat.add_sub_cancel] at hc ⊢
      have : (c + 1) * (t + 1) = t * (c + 1) + (c + 1) := by ring
      omega
  · intro x _ h1 y _ h2 hxy
    obtain ⟨k, t⟩ := x
    obtain ⟨k', t'⟩ := y
    simp only [Prod.mk.injEq] at hxy ⊢
    have hc : k + t * (k - 1) = e := by
      by_contra hc; apply h1; rw [if_neg hc, zero_div]
    have hc' : k' + t' * (k' - 1) = e := by
      by_contra hc; apply h2; rw [if_neg hc, zero_div]
    have hk : 1 ≤ k := by
      rcases k with _ | k
      · simp at hc; omega
      · omega
    have hk' : 1 ≤ k' := by
      rcases k' with _ | k'
      · simp at hc'; omega
      · omega
    omega
  · intro p hp hg
    obtain ⟨a, b⟩ := p
    rw [Nat.mem_divisorsAntidiagonal] at hp
    obtain ⟨hab, hd⟩ := hp
    simp only at hab
    have ha : 1 ≤ a := by
      rcases a with _ | a
      · simp at hab; omega
      · omega
    have hb : 1 ≤ b := by
      rcases b with _ | b
      · simp at hab; omega
      · omega
    have hbd : b ≤ e - 1 := by
      rw [← hab]; exact Nat.le_mul_of_pos_left b (by omega)
    have had : a ≤ e - 1 := by
      rw [← hab]; exact Nat.le_mul_of_pos_right a (by omega)
    have hcond : (a + 1) + (b - 1) * (a + 1 - 1) = e := by
      obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      have : a * (b' + 1) = b' * a + a := by ring
      omega
    have hval : (if (a + 1) + (b - 1) * (a + 1 - 1) = e then
        (-1:ℚ)^(b - 1) * ((a+1).choose (b - 1) : ℚ) else 0) / ((a + 1 : ℕ) : ℚ) = gpos (a, b) := by
      rw [if_pos hcond, gpos]; push_cast; rfl
    refine ⟨(a + 1, b - 1), ?_, ?_, ?_⟩
    · simp only [mem_product, mem_range]; omega
    · simp only; rw [hval]; exact hg
    · simp only [Prod.mk.injEq]; omega
  · intro x _ h
    obtain ⟨k, t⟩ := x
    simp only at h ⊢
    have hc : k + t * (k - 1) = e := by
      by_contra hc; apply h; rw [if_neg hc, zero_div]
    have hk : 1 ≤ k := by
      rcases k with _ | k
      · simp at hc; omega
      · omega
    rw [if_pos hc, gpos]
    simp only [Nat.add_sub_cancel, Nat.sub_add_cancel hk]
    push_cast [Nat.cast_sub hk]
    ring

theorem R2 (e R : ℕ) (he : 2 ≤ e) (hR : e ≤ R) :
    ∑ m ∈ range R, (-1:ℚ)^m * nc m e / (-(m:ℚ)) =
      ∑ p ∈ Nat.divisorsAntidiagonal (e - 1), gneg p := by
  have step1 : ∑ m ∈ range R, (-1:ℚ)^m * nc m e / (-(m:ℚ)) = ∑ x ∈ range R ×ˢ range (e+1),
      (-1:ℚ)^x.1 * (if x.1^2 + x.2*(x.1+1) = e then ((x.1+x.2-1).choose x.2 : ℚ) else 0) /
        (-(x.1:ℚ)) := by
    rw [sum_product]
    apply sum_congr rfl
    intro m _
    rw [nc, mul_sum, sum_div]
  rw [step1]
  apply sum_bij_ne_zero (fun x _ _ => (x.1 - 1 + x.2, x.1 + 1))
  · intro x hx h
    obtain ⟨m, t⟩ := x
    simp only at h ⊢
    have hc : m^2 + t * (m + 1) = e := by
      by_contra hc; apply h; rw [if_neg hc, mul_zero, zero_div]
    have hm : m ≠ 0 := by
      rintro rfl; apply h; simp
    rw [Nat.mem_divisorsAntidiagonal]
    refine ⟨?_, by omega⟩
    obtain ⟨c, rfl⟩ : ∃ c, m = c + 1 := ⟨m - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    have : (c + t) * (c + 1 + 1) + 1 = (c+1)^2 + t * (c + 1 + 1) := by ring
    omega
  · intro x _ h1 y _ h2 hxy
    obtain ⟨m, t⟩ := x
    obtain ⟨m', t'⟩ := y
    simp only [Prod.mk.injEq] at hxy ⊢
    have hm : m ≠ 0 := by
      rintro rfl; apply h1; simp
    have hm' : m' ≠ 0 := by
      rintro rfl; apply h2; simp
    omega
  · intro p hp hg
    obtain ⟨a, b⟩ := p
    rw [Nat.mem_divisorsAntidiagonal] at hp
    obtain ⟨hab, hd⟩ := hp
    simp only at hab
    have hb2 : 2 ≤ b := by
      by_contra hb; apply hg; rw [gneg, if_neg hb]
    have hba : b - 2 ≤ a := by
      by_contra hba; apply hg
      rw [gneg, if_pos hb2, Nat.choose_eq_zero_of_lt (by omega)]; simp
    have ha : 1 ≤ a := by
      rcases a with _ | a
      · simp at hab; omega
      · omega
    have hbd : b ≤ e - 1 := by
      rw [← hab]; exact Nat.le_mul_of_pos_left b (by omega)
    have had : a ≤ e - 1 := by
      rw [← hab]; exact Nat.le_mul_of_pos_right a (by omega)
    obtain ⟨c, rfl⟩ : ∃ c, b = c + 2 := ⟨b - 2, by omega⟩
    obtain ⟨s, rfl⟩ : ∃ s, a = c + s := ⟨a - c, by omega⟩
    have hcond : (c + 1)^2 + s * (c + 1 + 1) = e := by
      have : (c + 1)^2 + s * (c + 1 + 1) = (c + s) * (c + 2) + 1 := by ring
      omega
    refine ⟨(c + 1, s), ?_, ?_, ?_⟩
    · simp only [mem_product, mem_range]; omega
    · simp only
      rw [if_pos hcond]
      refine div_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) ?_) ?_
      · rw [Nat.cast_ne_zero]; exact Nat.choose_ne_zero (by omega)
      · exact neg_ne_zero.mpr (by positivity)
    · simp only [Prod.mk.injEq, and_true]
      omega
  · intro x _ h
    obtain ⟨m, t⟩ := x
    simp only at h ⊢
    have hc : m^2 + t * (m + 1) = e := by
      by_contra hc; apply h; rw [if_neg hc, mul_zero, zero_div]
    have hm : m ≠ 0 := by
      rintro rfl; apply h; simp
    obtain ⟨c, rfl⟩ : ∃ c, m = c + 1 := ⟨m - 1, by omega⟩
    rw [if_pos hc, gneg, if_pos (by omega)]
    simp only [Nat.add_sub_cancel, show c + 1 + 1 - 1 = c + 1 by omega,
      show c + 1 + 1 - 2 = c by omega, show c + 1 + t - 1 = c + t by omega]
    rw [show (c + t).choose t = (c + t).choose c from (Nat.choose_symm_add).symm]
    push_cast
    have h1 : ((c:ℚ) + 1) ≠ 0 := by positivity
    field_simp
    ring

theorem pair (a b : ℕ) (hb : 1 ≤ b) :
    gpos (a, b) + gneg (a, b) = if b = 1 then 1 / ((a:ℚ) + 1) else 0 := by
  rw [gpos, gneg]
  simp only
  by_cases h1 : b = 1
  · subst h1; simp
  · rw [if_neg h1, if_pos (by omega)]
    obtain ⟨c, rfl⟩ : ∃ c, b = c + 2 := ⟨b - 2, by omega⟩
    simp only [show c + 2 - 1 = c + 1 by omega, Nat.add_sub_cancel]
    have key := Nat.add_one_mul_choose_eq a c
    have key' : ((a:ℚ) + 1) * (a.choose c : ℚ) = ((a+1).choose (c+1) : ℚ) * ((c:ℚ) + 1) := by
      exact_mod_cast key
    have h3 : ((a:ℚ) + 1) ≠ 0 := by positivity
    have h4 : ((c + 2 : ℕ) : ℚ) - 1 = (c:ℚ) + 1 := by push_cast; ring
    rw [h4]
    have h5 : ((c:ℚ) + 1) ≠ 0 := by positivity
    field_simp
    linear_combination (-1:ℚ)^c * key'

theorem full (e : ℕ) (he : 1 ≤ e) :
    ∑ k ∈ range (2*e+2), pc k e / k + ∑ m ∈ range (2*e+2), (-1:ℚ)^m * nc m e / (-(m:ℚ)) =
      1 / (e:ℚ) := by
  rcases Nat.lt_or_ge e 2 with h | h
  · obtain rfl : e = 1 := by omega
    simp [Finset.sum_range_succ, pc, nc]
  · rw [R1 e (2*e+2) h (by omega), R2 e (2*e+2) h (by omega), ← sum_add_distrib]
    rw [sum_congr rfl (g := fun p : ℕ × ℕ => if p.2 = 1 then 1 / ((p.1:ℚ) + 1) else 0)]
    · rw [sum_eq_single (e - 1, 1)]
      · simp only [if_pos rfl]
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      · intro p hp hne
        rw [Nat.mem_divisorsAntidiagonal] at hp
        rw [if_neg]
        intro h1
        apply hne
        rw [h1, mul_one] at hp
        exact Prod.ext hp.1 h1
      · intro hn
        exfalso; apply hn
        rw [Nat.mem_divisorsAntidiagonal]; omega
    · intro p hp
      obtain ⟨a, b⟩ := p
      rw [Nat.mem_divisorsAntidiagonal] at hp
      apply pair
      rcases b with _ | b
      · simp at hp; omega
      · omega

theorem pc_big (k e : ℕ) (h : e < k) : pc k e = 0 := by
  apply sum_eq_zero; intro t _; rw [if_neg]; intro h'; omega

theorem nc_big (m e : ℕ) (h : e < m) : nc m e = 0 := by
  apply sum_eq_zero; intro t _; rw [if_neg]; intro h'
  have : m ≤ m ^ 2 := by nlinarith
  omega

theorem pc_odd (j e : ℕ) (he : e % 2 = 0) : pc (2*j+1) e = 0 := by
  apply sum_eq_zero; intro t _; rw [if_neg]; intro h'
  have : t * (2 * j + 1 - 1) = 2 * (t * j) := by rw [Nat.add_sub_cancel]; ring
  omega

theorem nc_odd (j e : ℕ) (he : e % 2 = 0) : nc (2*j+1) e = 0 := by
  apply sum_eq_zero; intro t _; rw [if_neg]; intro h'
  have : (2*j+1)^2 + t * (2 * j + 1 + 1) = 2 * (2*j*j + 2*j + t * (j + 1)) + 1 := by ring
  omega

theorem term_pos (i : ℕ) : lgfTerm ((i:ℤ)+1) =
    ι (C (1 / ((2*i+1 : ℕ) : ℚ)) * (X - X ^ (2*i+1)) ^ (2*i+1)) := by
  have h : 2 * ((i:ℤ) + 1) - 1 = ((2*i+1 : ℕ) : ℤ) := by push_cast; ring
  rw [lgfTerm, h, pos_term, Int.cast_natCast, div_cast _ _ (by positivity), one_div]

theorem term_neg (i : ℕ) : lgfTerm (-(i:ℤ)) =
    ι (C (1 / (-((2*i+1 : ℕ) : ℚ))) * (X ^ ((2*i+1) * (2*i+1)) * ((-1 : ℚ) ^ (2*i+1) •
      expand (2*i+1+1) (by omega)
        (mk fun n => ((((2*i+1 - 1) + n).choose (2*i+1 - 1) : ℕ) : ℚ))))) := by
  have h : 2 * (-(i:ℤ)) - 1 = -((2*i+1 : ℕ) : ℤ) := by push_cast; ring
  rw [lgfTerm, h, neg_term _ (by omega),
    div_cast _ _ (by push_cast; exact neg_ne_zero.mpr (by positivity)), one_div]
  push_cast
  rfl

theorem coeff_term_pos (i e : ℕ) :
    (lgfTerm ((i:ℤ)+1)).coeff (e : ℤ) = pc (2*i+1) e / ((2*i+1 : ℕ) : ℚ) := by
  rw [term_pos, HahnSeries.ofPowerSeries_apply_coeff, coeff_C_mul, coeff_pos]; ring

theorem coeff_term_neg (i e : ℕ) :
    (lgfTerm (-(i:ℤ))).coeff (e : ℤ) =
      (-1:ℚ)^(2*i+1) * nc (2*i+1) e / (-((2*i+1 : ℕ) : ℚ)) := by
  rw [term_neg, HahnSeries.ofPowerSeries_apply_coeff, coeff_C_mul, coeff_negs _ _ (by omega)]
  ring

theorem split_even_odd (f : ℕ → ℚ) (E : ℕ) :
    ∑ k ∈ range (2*E), f k = ∑ i ∈ range E, f (2*i) + ∑ i ∈ range E, f (2*i+1) := by
  induction E with
  | zero => simp
  | succ E ih =>
    rw [show 2 * (E+1) = 2*E + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ, sum_range_succ]
    ring

theorem Icc_range (h : ℕ → ℚ) (e : ℕ) : ∑ m ∈ Icc 1 e, h m = ∑ i ∈ range e, h (i+1) := by
  induction e with
  | zero => simp
  | succ e ih => rw [sum_Icc_succ_top (by omega), ih, sum_range_succ]

theorem pos_eq (m e : ℕ) : positiveCoeff m e = pc (2*m) e / ((2*m : ℕ) : ℚ) := by
  rw [positiveCoeff, pc]; push_cast; rfl

theorem neg_eq (m e : ℕ) : negativeCoeff m e =
    (-1:ℚ)^(2*m) * nc (2*m) e / (-((2*m : ℕ) : ℚ)) := by
  rw [negativeCoeff, nc, pow_mul]
  norm_num
  congr 1
  apply sum_congr rfl
  intro t _
  rw [show (2*m)^2 = 4*m^2 by ring]

/-- The sum of the coefficients of x^e over the finite window of indices. -/
theorem window (e : ℕ) :
    ∑ n ∈ (range e).image (fun i : ℕ => (i:ℤ)+1) ∪ (range (e+1)).image (fun i : ℕ => -(i:ℤ)),
      (lgfTerm n).coeff (e : ℤ) =
    ∑ i ∈ range e, pc (2*i+1) e / ((2*i+1 : ℕ) : ℚ) +
      ∑ i ∈ range (e+1), (-1:ℚ)^(2*i+1) * nc (2*i+1) e / (-((2*i+1 : ℕ) : ℚ)) := by
  rw [sum_union]
  · rw [sum_image (by intro a _ b _ h; simpa using h), sum_image (by intro a _ b _ h; simpa using h)]
    simp only [coeff_term_pos, coeff_term_neg]
  · rw [disjoint_left]
    intro n h1 h2
    simp only [mem_image, mem_range] at h1 h2
    obtain ⟨i, _, rfl⟩ := h1
    obtain ⟨j, _, h⟩ := h2
    omega

theorem outside (e : ℕ) (n : ℤ)
    (hn : n ∉ (range e).image (fun i : ℕ => (i:ℤ)+1) ∪ (range (e+1)).image (fun i : ℕ => -(i:ℤ))) :
    (lgfTerm n).coeff (e : ℤ) = 0 := by
  simp only [mem_union, mem_image, mem_range, not_or, not_exists, not_and] at hn
  rcases le_or_gt n 0 with h | h
  · obtain ⟨i, rfl⟩ : ∃ i : ℕ, n = -(i:ℤ) := ⟨(-n).toNat, by omega⟩
    have hi : e + 1 ≤ i := by
      by_contra hc; exact hn.2 i (by omega) rfl
    rw [coeff_term_neg, nc_big _ _ (by omega)]; simp
  · obtain ⟨i, rfl⟩ : ∃ i : ℕ, n = (i:ℤ) + 1 := ⟨(n - 1).toNat, by omega⟩
    have hi : e ≤ i := by
      by_contra hc; exact hn.1 i (by omega) rfl
    rw [coeff_term_pos, pc_big _ _ (by omega)]; simp

theorem lgfOf_coeff (f : ℕ → ℚ) (e : ℕ) :
    (lgfOf f).coeff (e : ℤ) = if e % 2 = 1 then f ((e + 1) / 2) / (e : ℚ) else 0 := by
  rw [lgfOf, HahnSeries.ofPowerSeries_apply_coeff, coeff_mk]

theorem hasSum_nat (e : ℕ) :
    HasSum (fun n : ℤ => (lgfTerm n).coeff (e : ℤ)) ((lgfOf a).coeff (e : ℤ)) := by
  have hs : HasSum (fun n : ℤ => (lgfTerm n).coeff (e : ℤ))
      (∑ n ∈ (range e).image (fun i : ℕ => (i:ℤ)+1) ∪ (range (e+1)).image (fun i : ℕ => -(i:ℤ)),
        (lgfTerm n).coeff (e : ℤ)) := hasSum_sum_of_ne_finset_zero (outside e)
  convert hs using 1
  rw [window, lgfOf_coeff]
  split_ifs with hodd
  · have he : 1 ≤ e := by omega
    have hF := full e he
    rw [show 2*e+2 = 2*(e+1) by ring, split_even_odd, split_even_odd] at hF
    rw [sum_range_succ (fun i => pc (2*i+1) e / ((2*i+1 : ℕ) : ℚ)) e] at hF
    rw [pc_big (2*e+1) e (by omega)] at hF
    rw [sum_range_succ' (fun i => pc (2*i) e / ((2*i : ℕ) : ℚ)),
      sum_range_succ' (fun i => (-1:ℚ)^(2*i) * nc (2*i) e / (-((2*i : ℕ) : ℚ)))] at hF
    have hS : ∑ m ∈ Icc 1 e, (positiveCoeff m e + negativeCoeff m e) =
        ∑ i ∈ range e, pc (2*(i+1)) e / ((2*(i+1) : ℕ) : ℚ) +
          ∑ i ∈ range e, (-1:ℚ)^(2*(i+1)) * nc (2*(i+1)) e / (-((2*(i+1) : ℕ) : ℚ)) := by
      rw [Icc_range, ← sum_add_distrib]
      apply sum_congr rfl; intro i _; rw [pos_eq, neg_eq]
    have hn : 2 * ((e + 1) / 2) - 1 = e := by omega
    have ha : a ((e + 1) / 2) = 1 - (e : ℚ) * ∑ m ∈ Icc 1 e, (positiveCoeff m e + negativeCoeff m e) := by
      show (1 : ℚ) - ((2 * ((e + 1) / 2) - 1 : ℕ) : ℚ) *
        ∑ m ∈ Icc 1 (2 * ((e + 1) / 2) - 1),
          (positiveCoeff m (2 * ((e + 1) / 2) - 1) + negativeCoeff m (2 * ((e + 1) / 2) - 1)) = _
      rw [hn]
    rw [ha, hS]
    have he0 : (e : ℚ) ≠ 0 := by positivity
    simp only [Nat.cast_zero, div_zero, mul_zero, zero_div, neg_zero, add_zero] at hF
    field_simp
    field_simp at hF
    linear_combination (-1:ℚ) * hF
  · have he : e % 2 = 0 := by omega
    rw [sum_eq_zero, sum_eq_zero]
    · simp
    · intro i _; rw [nc_odd i e he]; simp
    · intro i _; rw [pc_odd i e he]; simp

theorem hasSum_all (N : ℤ) :
    HasSum (fun n : ℤ => (lgfTerm n).coeff N) ((lgfOf a).coeff N) := by
  rcases lt_or_ge N 0 with h | h
  · have h1 : ∀ n : ℤ, (lgfTerm n).coeff N = 0 := by
      intro n
      rcases le_or_gt n 0 with h' | h'
      · obtain ⟨i, rfl⟩ : ∃ i : ℕ, n = -(i:ℤ) := ⟨(-n).toNat, by omega⟩
        rw [term_neg, coeff_neg _ _ h]
      · obtain ⟨i, rfl⟩ : ∃ i : ℕ, n = (i:ℤ) + 1 := ⟨(n - 1).toNat, by omega⟩
        rw [term_pos, coeff_neg _ _ h]
    have h2 : (lgfOf a).coeff N = 0 := by rw [lgfOf, coeff_neg _ _ h]
    rw [h2]
    simp only [h1]
    exact hasSum_zero
  · obtain ⟨e, rfl⟩ : ∃ e : ℕ, N = (e : ℤ) := ⟨N.toNat, by omega⟩
    exact hasSum_nat e

theorem unique_f (f : ℕ → ℚ)
    (hf : ∀ N : ℤ, HasSum (fun n : ℤ => (lgfTerm n).coeff N) ((lgfOf f).coeff N))
    (n : ℕ) (hn : 1 ≤ n) : f n = a n := by
  have h := (hf ((2*n-1 : ℕ) : ℤ)).unique (hasSum_all ((2*n-1 : ℕ) : ℤ))
  rw [lgfOf_coeff, lgfOf_coeff, if_pos (by omega), if_pos (by omega),
    show (2*n-1+1)/2 = n by omega] at h
  have h0 : ((2*n-1 : ℕ) : ℚ) ≠ 0 := by
    rw [Nat.cast_ne_zero]; omega
  field_simp at h
  exact h

end Q5A

open OMA.S_oeis_a293129_c2 in
theorem Q5A.parent_main : ∀ n : ℕ, 1 ≤ n → a (2^n + 1) = 1 := by
  intro n hn
  have he : 2 * (2 ^ n + 1) - 1 = 2 ^ (n + 1) + 1 := by
    have h2 : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
    omega
  have hsum : ∑ m ∈ Finset.Icc 1 (2 ^ (n + 1) + 1),
      (positiveCoeff m (2 ^ (n + 1) + 1) + negativeCoeff m (2 ^ (n + 1) + 1)) = 0 := by
    apply Finset.sum_eq_zero
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.1 hm).1
    rw [Q5P.pos_zero n m hn hm1, Q5P.neg_zero n m hm1, add_zero]
  show (1 : ℚ) - ((2 * (2 ^ n + 1) - 1 : ℕ) : ℚ) *
      ∑ m ∈ Finset.Icc 1 (2 * (2 ^ n + 1) - 1),
        (positiveCoeff m (2 * (2 ^ n + 1) - 1) + negativeCoeff m (2 * (2 ^ n + 1) - 1)) = 1
  simp [he, hsum]

theorem OMA.solution : type_of% @OMA.S_oeis_a293129_c2.main := by
  refine ⟨Q5A.parent_main, Q5A.hasSum_all, ?_⟩
  intro f hf n hn
  rw [Q5A.unique_f f hf _ (Nat.le_add_left 1 _)]
  exact Q5A.parent_main n hn
