import OMAStatements.S_oeis_a373687
import Mathlib

namespace OMA_A373687
open OMA.S_oeis_a373687

lemma bits (k : ℕ) : ∀ t < 2 ^ k, ∃ S ⊆ Finset.range k, ∑ i ∈ S, 2 ^ i = t := by
  induction k with
  | zero => intro t ht; exact ⟨∅, by simp, by simp at ht ⊢; omega⟩
  | succ k ih =>
    intro t ht
    rw [pow_succ] at ht
    by_cases h : t < 2 ^ k
    · obtain ⟨S, hS, h2⟩ := ih t h
      exact ⟨S, hS.trans (Finset.range_mono (by omega)), h2⟩
    · obtain ⟨S, hS, h2⟩ := ih (t - 2 ^ k) (by omega)
      have hk : k ∉ S := fun hm => by simpa using hS hm
      refine ⟨insert k S, ?_, ?_⟩
      · intro i hi
        rcases Finset.mem_insert.1 hi with rfl | hi
        · simp
        · have := Finset.mem_range.1 (hS hi)
          exact Finset.mem_range.2 (by omega)
      · rw [Finset.sum_insert hk, h2]; omega

lemma prac_odd (k m : ℕ) (hm : m % 2 = 1) (h : m < 2 ^ (k + 1)) : IsPractical (2 ^ k * m) := by
  have hne : 2 ^ k * m ≠ 0 := Nat.mul_ne_zero (by positivity) (by omega)
  refine ⟨Nat.pos_of_ne_zero hne, ?_⟩
  intro t ht htl
  by_cases h1 : m = 1
  · subst h1
    obtain ⟨S, hS, h2⟩ := bits (k + 1) t (by rw [pow_succ]; omega)
    refine ⟨S.image (fun i => 2 ^ i), ?_, ?_⟩
    · intro d hd
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hd
      have := Finset.mem_range.1 (hS hi)
      exact Nat.mem_divisors.2 ⟨by rw [mul_one]; exact pow_dvd_pow 2 (by omega), hne⟩
    · rw [Finset.sum_image]
      · exact h2
      · intro a _ b _ hab
        exact Nat.pow_right_injective (le_refl 2) hab
  · have hmp : 0 < m := by omega
    have hq : t / m < 2 ^ (k + 1) := by
      have : t / m ≤ 2 ^ k := Nat.div_le_of_le_mul (by rw [mul_comm]; exact htl)
      rw [pow_succ]; omega
    obtain ⟨S, hS, h2⟩ := bits (k + 1) (t % m) ((Nat.mod_lt _ hmp).trans h)
    obtain ⟨R, hR, h3⟩ := bits (k + 1) (t / m) hq
    refine ⟨S.image (fun i => 2 ^ i) ∪ R.image (fun i => m * 2 ^ i), ?_, ?_⟩
    · intro d hd
      rcases Finset.mem_union.1 hd with hd | hd
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hd
        have := Finset.mem_range.1 (hS hi)
        exact Nat.mem_divisors.2 ⟨(pow_dvd_pow 2 (by omega)).mul_right m, hne⟩
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hd
        have := Finset.mem_range.1 (hR hi)
        refine Nat.mem_divisors.2 ⟨?_, hne⟩
        rw [mul_comm]
        exact Nat.mul_dvd_mul_right (pow_dvd_pow 2 (by omega)) m
    · rw [Finset.sum_union, Finset.sum_image, Finset.sum_image, ← Finset.mul_sum, h2, h3]
      · exact Nat.mod_add_div t m
      · intro a _ b _ hab
        exact Nat.pow_right_injective (le_refl 2) (Nat.eq_of_mul_eq_mul_left hmp hab)
      · intro a _ b _ hab
        exact Nat.pow_right_injective (le_refl 2) hab
      · rw [Finset.disjoint_left]
        intro d hd he
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hd
        obtain ⟨j, hj, hij⟩ := Finset.mem_image.1 he
        have hdv : m ∣ 2 ^ i := ⟨2 ^ j, hij.symm⟩
        obtain ⟨l, _, hl⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hdv
        rcases l with _ | l
        · simp at hl; exact h1 hl
        · rw [pow_succ] at hl; omega

lemma prac (m : ℕ) : ∀ k, 0 < m → m < 2 ^ (k + 1) → IsPractical (2 ^ k * m) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro k h0 h
    by_cases hm : m % 2 = 1
    · exact prac_odd k m hm h
    · have h2 : 2 ^ k * m = 2 ^ (k + 1) * (m / 2) := by
        have : m = 2 * (m / 2) := by omega
        rw [pow_succ, mul_assoc, ← this]
      rw [h2]
      exact ih (m / 2) (by omega) (k + 1) (by omega) (by rw [pow_succ]; omega)

lemma hensel3 (a : ℕ) (ha : a % 8 = 3) (j : ℕ) :
    ∃ v : ℕ, v % 2 = 1 ∧ v < 2 ^ (j + 1) ∧ ∃ c : ℤ, (a : ℤ) - 3 * (v : ℤ) ^ 2 = 2 ^ (j + 3) * c := by
  induction j with
  | zero => exact ⟨1, rfl, by norm_num, ((a / 8 : ℕ) : ℤ), by push_cast; omega⟩
  | succ j ih =>
    obtain ⟨v, hv, hvl, c, hc⟩ := ih
    rcases Int.even_or_odd' c with ⟨d, rfl | rfl⟩
    · exact ⟨v, hv, hvl.trans (Nat.pow_lt_pow_right (by norm_num) (by omega)), d, by rw [hc]; ring⟩
    · have h4 : 2 ^ (j + 1 + 1) = 2 * 2 ^ (j + 1) := by ring
      obtain ⟨e, he⟩ : ∃ e, v = 2 * e + 1 := ⟨v / 2, by omega⟩
      refine ⟨2 ^ (j + 1 + 1) - v, by omega, by omega, d + 3 * (e : ℤ) + 2 - 3 * (2 : ℤ) ^ j, ?_⟩
      rw [Nat.cast_sub (by omega)]
      subst he
      push_cast at hc ⊢
      linear_combination hc

lemma pent_sum_eq (S D : ℕ) (hSD : D ≤ S) (hS : S % 2 = 1) (hD : D % 2 = 1) :
    4 * ((pentagonal (((S + D) / 2 : ℕ) : ℤ) : ℤ) + (pentagonal (((S - D) / 2 : ℕ) : ℤ) : ℤ)) =
      3 * (S : ℤ) ^ 2 - 2 * (S : ℤ) + 3 * (D : ℤ) ^ 2 := by
  set x : ℕ := (S + D) / 2
  set y : ℕ := (S - D) / 2
  have hxy : (x : ℤ) + (y : ℤ) = (S : ℤ) := by
    have : x + y = S := by omega
    exact_mod_cast this
  have hxy' : (x : ℤ) - (y : ℤ) = (D : ℤ) := by
    have : x = y + D := by omega
    have : (x : ℤ) = (y : ℤ) + (D : ℤ) := by exact_mod_cast this
    linarith
  have hx := two_mul_natCast_pentagonal (x : ℤ)
  have hy := two_mul_natCast_pentagonal (y : ℤ)
  rw [← hxy, ← hxy']
  linear_combination 2 * hx + 2 * hy

lemma step_S (n j S : ℕ)
    (hS_mod : S % 4 = if n % 2 = 0 then 3 else 1)
    (hS_ge : 2 ^ (j + 1) ≤ S)
    (hlo : 3 * S ^ 2 - 2 * S + 3 * (2 ^ (j + 1) - 1) ^ 2 < 4 * n)
    (hhi : 4 * n < 3 * S ^ 2 - 2 * S + 32 * 4 ^ j) :
    ∃ p x y : ℕ, IsPractical p ∧ n = p + pentagonal (x : ℤ) + pentagonal (y : ℤ) := by
  have h2ge : 2 ≤ 2 ^ (j + 1) := by
    have : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    rw [pow_succ]; omega
  have hS_odd : S % 2 = 1 := by split_ifs at hS_mod <;> omega
  have hT_ge : 2 * S ≤ 3 * S ^ 2 := by nlinarith
  set T : ℕ := 3 * S ^ 2 - 2 * S
  have hT_mod : T % 8 = if n % 2 = 0 then 5 else 1 := by
    obtain ⟨q, hq⟩ : ∃ q, S = 4 * q + S % 4 := ⟨S / 4, by omega⟩
    have hT_eq : T + 2 * S = 3 * S ^ 2 := Nat.sub_add_cancel hT_ge
    split_ifs at hS_mod ⊢
    · rw [hS_mod] at hq
      have : 3 * S ^ 2 - 2 * S = 48 * q ^ 2 + 64 * q + 21 := by
        zify [hT_ge]; rw [hq]; push_cast; ring
      change (3 * S ^ 2 - 2 * S) % 8 = 5
      rw [this]; omega
    · rw [hS_mod] at hq
      have : 3 * S ^ 2 - 2 * S = 48 * q ^ 2 + 16 * q + 1 := by
        zify [hT_ge]; rw [hq]; push_cast; ring
      change (3 * S ^ 2 - 2 * S) % 8 = 1
      rw [this]; omega
  set a : ℕ := 4 * n - T
  have ha_add : T + a = 4 * n := Nat.add_sub_of_le (by omega)
  have ha_mod : a % 8 = 3 := by
    split_ifs at hT_mod <;> omega
  obtain ⟨D, hD_odd, hD_lt, c, hc⟩ := hensel3 a ha_mod j
  have hD_le : D ≤ 2 ^ (j + 1) - 1 := by omega
  have hD_le_S : D ≤ S := by omega
  have hD2_le : 3 * (D : ℤ) ^ 2 ≤ 3 * ((2 ^ (j + 1) - 1 : ℕ) : ℤ) ^ 2 := by
    have : (D : ℤ) ≤ ((2 ^ (j + 1) - 1 : ℕ) : ℤ) := by exact_mod_cast hD_le
    nlinarith
  have hT_cast : (T : ℤ) = 3 * (S : ℤ) ^ 2 - 2 * (S : ℤ) := by
    have : (T : ℤ) + 2 * (S : ℤ) = 3 * (S : ℤ) ^ 2 := by exact_mod_cast Nat.sub_add_cancel hT_ge
    linarith
  have ha_cast : (a : ℤ) = 4 * (n : ℤ) - (T : ℤ) := by
    have : (T : ℤ) + (a : ℤ) = 4 * (n : ℤ) := by exact_mod_cast ha_add
    linarith
  have hlo' : (T : ℤ) + 3 * ((2 ^ (j + 1) - 1 : ℕ) : ℤ) ^ 2 < 4 * (n : ℤ) := by
    exact_mod_cast hlo
  have hhi' : 4 * (n : ℤ) < (T : ℤ) + 32 * (4 : ℤ) ^ j := by
    exact_mod_cast hhi
  have hc_pos : 0 < c := by
    have hmul : 0 < (2 : ℤ) ^ (j + 3) * c := by linarith
    exact (mul_pos_iff_of_pos_left (by positivity)).1 hmul
  have hc_lt : c < (2 : ℤ) ^ (j + 2) := by
    have hpow : (2 : ℤ) ^ (j + 3) * (2 : ℤ) ^ (j + 2) = 32 * (4 : ℤ) ^ j := by
      have h4 : (4 : ℤ) ^ j = (2 : ℤ) ^ j * (2 : ℤ) ^ j := by
        rw [← mul_pow]; norm_num
      rw [h4, pow_add, pow_add]; ring
    have hmul : (2 : ℤ) ^ (j + 3) * c < (2 : ℤ) ^ (j + 3) * (2 : ℤ) ^ (j + 2) := by
      rw [hpow]; nlinarith [sq_nonneg (D : ℤ)]
    exact lt_of_mul_lt_mul_left hmul (by positivity)
  lift c to ℕ using hc_pos.le
  refine ⟨2 ^ (j + 1) * c, (S + D) / 2, (S - D) / 2,
    prac c (j + 1) (by exact_mod_cast hc_pos) (by exact_mod_cast hc_lt), ?_⟩
  have hps := pent_sum_eq S D hD_le_S hS_odd hD_odd
  have h4eq : 4 * (n : ℤ) = 4 * (((2 ^ (j + 1) * c : ℕ) : ℤ) +
      (pentagonal (((S + D) / 2 : ℕ) : ℤ) : ℤ) + (pentagonal (((S - D) / 2 : ℕ) : ℤ) : ℤ)) := by
    have hpow2 : 4 * ((2 ^ (j + 1) * c : ℕ) : ℤ) = (2 : ℤ) ^ (j + 3) * (c : ℤ) := by
      push_cast; rw [pow_add, pow_add]; ring
    linarith
  have hzeq : (n : ℤ) = ((2 ^ (j + 1) * c + pentagonal (((S + D) / 2 : ℕ) : ℤ) +
      pentagonal (((S - D) / 2 : ℕ) : ℤ) : ℕ) : ℤ) := by
    simp only [Nat.cast_add]
    linarith
  exact_mod_cast hzeq

lemma quad_mono (a b : ℕ) (h1 : 1 ≤ a) (hab : a ≤ b) : 3 * a ^ 2 - 2 * a ≤ 3 * b ^ 2 - 2 * b := by
  have ha : 2 * a ≤ 3 * a ^ 2 := by nlinarith
  have hb : 2 * b ≤ 3 * b ^ 2 := by nlinarith
  zify [ha, hb]
  nlinarith

lemma step_m (n j m : ℕ) (hj : 4 ≤ j) (hm : 4 ≤ m)
    (hlo : 3 * (m * 2 ^ (j - 1) + 3) ^ 2 + 48 * (2 ^ (j - 1)) ^ 2 + 3 <
      4 * n + 2 * (m * 2 ^ (j - 1) + 3) + 24 * 2 ^ (j - 1))
    (hhi : 4 * n + 2 * (m * 2 ^ (j - 1) + 1) <
      3 * (m * 2 ^ (j - 1) + 1) ^ 2 + 128 * (2 ^ (j - 1)) ^ 2) :
    ∃ p x y : ℕ, IsPractical p ∧ n = p + pentagonal (x : ℤ) + pentagonal (y : ℤ) := by
  have hQ8 : 8 ≤ 2 ^ (j - 1) :=
    le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega : 3 ≤ j - 1))
  have hQ_div4 : ∃ t, 2 ^ (j - 1) = 4 * t := by
    refine ⟨2 ^ (j - 3), ?_⟩
    have hsub : j - 1 = (j - 3) + 2 := by omega
    rw [hsub, pow_add]
    ring
  have h2j1 : 2 ^ (j + 1) = 4 * 2 ^ (j - 1) := by
    have : j + 1 = (j - 1) + 2 := by omega
    rw [this, pow_add]; ring
  have h4j : 4 ^ j = 4 * (2 ^ (j - 1)) ^ 2 := by
    have h1 : 4 ^ j = 4 * 4 ^ (j - 1) := by
      have : j = (j - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ]
      ring
    have h2 : 4 ^ (j - 1) = (2 ^ (j - 1)) ^ 2 := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul]
    rw [h1, h2]
  set Q : ℕ := 2 ^ (j - 1)
  let s0 : ℕ := if n % 2 = 0 then 3 else 1
  have hs0_lo : 1 ≤ s0 := by dsimp [s0]; split_ifs <;> omega
  have hs0_hi : s0 ≤ 3 := by dsimp [s0]; split_ifs <;> omega
  have hS_mod : (m * Q + s0) % 4 = if n % 2 = 0 then 3 else 1 := by
    obtain ⟨t, ht⟩ := hQ_div4
    change (m * Q + s0) % 4 = s0
    rw [ht, show m * (4 * t) = 4 * (m * t) by ring]
    dsimp [s0]; split_ifs <;> omega
  have hS_ge : 2 ^ (j + 1) ≤ m * Q + s0 := by
    rw [h2j1]
    have : 4 * Q ≤ m * Q := Nat.mul_le_mul_right Q hm
    omega
  have hsq_4Q : 3 * (4 * Q - 1) ^ 2 + 24 * Q = 48 * Q ^ 2 + 3 := by
    have h1 : 1 ≤ 4 * Q := by omega
    zify [h1]; ring
  have hmono_lo : 3 * (m * Q + s0) ^ 2 - 2 * (m * Q + s0) ≤
      3 * (m * Q + 3) ^ 2 - 2 * (m * Q + 3) :=
    quad_mono (m * Q + s0) (m * Q + 3) (by omega) (by omega)
  have hmono_hi : 3 * (m * Q + 1) ^ 2 - 2 * (m * Q + 1) ≤
      3 * (m * Q + s0) ^ 2 - 2 * (m * Q + s0) :=
    quad_mono (m * Q + 1) (m * Q + s0) (by omega) (by omega)
  have hsub1 : 2 * (m * Q + 3) ≤ 3 * (m * Q + 3) ^ 2 := by
    have : 1 ≤ m * Q + 3 := by omega
    nlinarith
  have hsub2 : 2 * (m * Q + 1) ≤ 3 * (m * Q + 1) ^ 2 := by
    have : 1 ≤ m * Q + 1 := by omega
    nlinarith
  refine step_S n j (m * Q + s0) hS_mod hS_ge ?_ ?_
  · rw [h2j1]; omega
  · rw [h4j]; omega

set_option maxHeartbeats 1000000 in
lemma big (n j : ℕ) (hj : 4 ≤ j) (hl : 26 * 4 ^ j ≤ 4 * n) (hu : 4 * n < 104 * 4 ^ j) :
    ∃ p x y : ℕ, IsPractical p ∧ n = p + pentagonal (x : ℤ) + pentagonal (y : ℤ) := by
  have hQ8 : 8 ≤ 2 ^ (j - 1) :=
    le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega : 3 ≤ j - 1))
  have h4j : 4 ^ j = 4 * (2 ^ (j - 1)) ^ 2 := by
    have h1 : 4 ^ j = 4 * 4 ^ (j - 1) := by
      have : j = (j - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ]
      ring
    have h2 : 4 ^ (j - 1) = (2 ^ (j - 1)) ^ 2 := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul]
    rw [h1, h2]
  rw [h4j] at hl hu
  by_cases h1 : 4 * n < 44 * (4 * (2 ^ (j - 1)) ^ 2)
  · exact step_m n j 4 hj (by norm_num) (by nlinarith) (by nlinarith)
  · by_cases h2 : 4 * n < 59 * (4 * (2 ^ (j - 1)) ^ 2)
    · exact step_m n j 6 hj (by norm_num) (by nlinarith) (by nlinarith)
    · by_cases h3 : 4 * n < 68 * (4 * (2 ^ (j - 1)) ^ 2)
      · exact step_m n j 7 hj (by norm_num) (by nlinarith) (by nlinarith)
      · by_cases h4 : 4 * n < 80 * (4 * (2 ^ (j - 1)) ^ 2)
        · exact step_m n j 8 hj (by norm_num) (by nlinarith) (by nlinarith)
        · by_cases h5 : 4 * n < 92 * (4 * (2 ^ (j - 1)) ^ 2)
          · exact step_m n j 9 hj (by norm_num) (by nlinarith) (by nlinarith)
          · exact step_m n j 10 hj (by norm_num) (by nlinarith) (by nlinarith)

def pentNat (x : ℕ) : ℕ := x * (3 * x - 1) / 2

lemma pentNat_eq (x : ℕ) : pentNat x = pentagonal (x : ℤ) := by
  have h2 := two_mul_natCast_pentagonal (x : ℤ)
  rcases x with _ | x
  · simp [pentNat, pentagonal]
  · unfold pentNat
    have hev : 2 ∣ (x + 1) * (3 * (x + 1) - 1) := by
      rcases Nat.even_or_odd' x with ⟨k, rfl | rfl⟩
      · refine ⟨(2 * k + 1) * (3 * k + 1), ?_⟩
        rw [show 3 * (2 * k + 1) - 1 = 6 * k + 2 by omega]; ring
      · refine ⟨(k + 1) * (6 * k + 5), ?_⟩
        rw [show 3 * (2 * k + 1 + 1) - 1 = 6 * k + 5 by omega]; ring
    have hmul_nat : 2 * ((x + 1) * (3 * (x + 1) - 1) / 2) = (x + 1) * (3 * (x + 1) - 1) :=
      Nat.mul_div_cancel' hev
    have hsub : 1 ≤ 3 * (x + 1) := by omega
    have hmul : 2 * (((x + 1) * (3 * (x + 1) - 1) / 2 : ℕ) : ℤ) =
        ((x + 1 : ℕ) : ℤ) * (3 * ((x + 1 : ℕ) : ℤ) - 1) := by
      have hc : ((2 * ((x + 1) * (3 * (x + 1) - 1) / 2) : ℕ) : ℤ) =
          (((x + 1) * (3 * (x + 1) - 1) : ℕ) : ℤ) := by exact_mod_cast hmul_nat
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hsub] at hc
      push_cast at hc ⊢
      exact hc
    have : (((x + 1) * (3 * (x + 1) - 1) / 2 : ℕ) : ℤ) = (pentagonal ((x + 1 : ℕ) : ℤ) : ℤ) := by
      linarith
    exact_mod_cast this

def good (p : ℕ) : Bool := Nat.blt 0 p && Nat.blt p (2 * (Nat.gcd p 4096 * Nat.gcd p 4096))

def chk (n : ℕ) : Bool :=
  (List.range 36).any fun y =>
    (List.range 36).any fun x =>
      Nat.ble (pentNat x + pentNat y) n && good (n - (pentNat x + pentNat y))

lemma small : (List.range 1664).all (fun n => chk (n + 1)) = true := by decide +kernel

lemma good_prac (p : ℕ) (h : good p = true) : IsPractical p := by
  unfold good at h
  simp only [Bool.and_eq_true, Nat.blt_eq] at h
  obtain ⟨h0, h1⟩ := h
  have : Nat.gcd p 4096 ∣ 2 ^ 12 := Nat.gcd_dvd_right p 4096
  obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 this
  rw [hk] at h1
  obtain ⟨m, hm⟩ : 2 ^ k ∣ p := hk ▸ Nat.gcd_dvd_left p 4096
  rw [hm]
  apply prac
  · rcases Nat.eq_zero_or_pos m with h | h
    · subst h; omega
    · exact h
  · rw [hm] at h1
    have : 2 ^ k * m < 2 ^ k * (2 ^ (k + 1)) := by rw [pow_succ]; linarith
    exact Nat.lt_of_mul_lt_mul_left this

end OMA_A373687

theorem OMA.solution : type_of% @OMA.S_oeis_a373687.main := by
  intro n hn
  by_cases h : n ≤ 1664
  · have h1 := List.all_eq_true.1 OMA_A373687.small (n - 1) (List.mem_range.2 (by omega))
    rw [show n - 1 + 1 = n by omega] at h1
    unfold OMA_A373687.chk at h1
    obtain ⟨y, _, h2⟩ := List.any_eq_true.1 h1
    obtain ⟨x, _, h3⟩ := List.any_eq_true.1 h2
    simp only [Bool.and_eq_true, Nat.ble_eq] at h3
    obtain ⟨hle, hgood⟩ := h3
    have h4 := OMA_A373687.good_prac _ hgood
    refine ⟨n - (OMA_A373687.pentNat x + OMA_A373687.pentNat y), x, y, h4, ?_⟩
    rw [← OMA_A373687.pentNat_eq x, ← OMA_A373687.pentNat_eq y]
    omega
  · have h0 : (4 * n) / 26 ≠ 0 := by omega
    have h1 := Nat.pow_log_le_self 4 h0
    have h2 := Nat.lt_pow_succ_log_self (b := 4) (by norm_num) ((4 * n) / 26)
    have h3 : 4 ≤ Nat.log 4 ((4 * n) / 26) :=
      Nat.le_log_of_pow_le (by norm_num) (by norm_num; omega)
    rw [Nat.succ_eq_add_one, pow_succ] at h2
    exact OMA_A373687.big n _ h3 (by omega) (by omega)
