import OMAStatements.S_oeis_a160481_c2
import Mathlib

/-!
Proof of the completing edition of A160481. Part (i) is the proof on upstream main (closest to
PR #124155 by @danfoinfo-sketch), copied with its namespace renamed. Part (ii) puts the scaled
Catalan sum in closed form, reads off its numerator in lowest terms through the exact power of 2
in binomial(2k, k), and compares with (i).
-/

namespace C2A160481

open OMA.S_oeis_a160481_c2 Finset

theorem E (n : ℕ) : a n = ∑ i ∈ range (n - 1), beta n (i + 1) := by
  unfold a; induction n - 1 with
  | zero => rfl
  | succ N ih => rw [sum_Icc_succ_top (by omega), ih, sum_range_succ]

theorem R (k : ℕ) : a (k + 2) = 4 * ((k : ℤ) + 1) * k * a (k + 1) - (2 * k).factorial := by
  have A : ∑ i ∈ range k, beta (k + 2) (i + 1 + 1) = (2 * ((k + 1 : ℕ) : ℤ) - 1) ^ 2 *
      ∑ i ∈ range k, beta (k + 1) (i + 1 + 1) - ∑ i ∈ range k, beta (k + 1) (i + 1) := by
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun i hi => by rw [beta, if_neg (by simpa using hi), if_neg (by omega)]
  have B := sum_range_succ' (fun i => beta (k + 1) (i + 1)) k
  simp [sum_range_succ, show beta (k + 1) (k + 1) = 0 by simp [beta]] at B
  rw [E, E, Nat.succ_sub_one, Nat.succ_sub_one, sum_range_succ', zero_add,
    beta, if_neg (by omega), if_pos rfl, show 2 * (k + 1) - 2 = 2 * k by omega]
  push_cast at A ⊢; linear_combination A - (2 * ((k : ℤ) + 1) - 1) ^ 2 * B

theorem K (k : ℕ) : a (k + 2) = (2 * k + 1).factorial - 2 ^ (2 * k + 1) * (k + 1).factorial * k.factorial := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [R, ih, show 2 * (k + 1) = 2 * k + 1 + 1 by omega]
    simp [Nat.factorial_succ, pow_succ]; ring

theorem herzog : ∀ n : ℕ, 2 ≤ n →
    a n = ((2 * n - 3).factorial : ℤ)
      - 2 ^ (2 * n - 3) * ((n - 1).factorial : ℤ) * ((n - 2).factorial : ℤ) := by
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [K, show 2 * (k + 2) - 3 = 2 * k + 1 by omega]; simp

theorem sum_closed (m : ℕ) :
    ∑ k ∈ range (m + 1), ((Nat.choose (2 * k) k : ℚ) / (k + 1) / 4 ^ k) =
      2 - 2 * (Nat.centralBinom (m + 1) : ℚ) / 4 ^ (m + 1) := by
  induction m with
  | zero => simp [Nat.centralBinom]; norm_num
  | succ m ih =>
    rw [sum_range_succ, ih, ← Nat.centralBinom_eq_two_mul_choose]
    have h := Nat.succ_mul_centralBinom_succ (m + 1)
    have hc : ((m + 1 + 1 : ℕ) : ℚ) * (Nat.centralBinom (m + 1 + 1) : ℚ) =
        2 * (2 * ((m + 1 : ℕ) : ℚ) + 1) * (Nat.centralBinom (m + 1) : ℚ) := by
      exact_mod_cast h
    have hm : ((m : ℚ) + 1 + 1) ≠ 0 := by positivity
    have hc' : (Nat.centralBinom (m + 1 + 1) : ℚ) =
        2 * (2 * ((m : ℚ) + 1) + 1) * (Nat.centralBinom (m + 1) : ℚ) / ((m : ℚ) + 1 + 1) := by
      rw [eq_div_iff hm]; push_cast at hc; linarith
    rw [hc']
    push_cast
    field_simp
    ring

theorem odd_df (m : ℕ) : Odd (2 * m + 1).doubleFactorial := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by ring, Nat.doubleFactorial_add_two]
    exact Odd.mul (by rw [show 2 * m + 1 + 2 = 2 * (m + 1) + 1 by ring]; exact odd_two_mul_add_one _) ih

theorem fact_even (m : ℕ) :
    (2 * (m + 1)).factorial = 2 ^ (m + 1) * (m + 1).factorial * (2 * m + 1).doubleFactorial := by
  rw [show 2 * (m + 1) = (2 * m + 1) + 1 by ring, Nat.factorial_eq_mul_doubleFactorial,
    show 2 * m + 1 + 1 = 2 * (m + 1) by ring, Nat.doubleFactorial_two_mul]

theorem fact_odd (m : ℕ) :
    (2 * m + 1).factorial = (2 * m + 1).doubleFactorial * 2 ^ m * m.factorial := by
  rw [Nat.factorial_eq_mul_doubleFactorial, Nat.doubleFactorial_two_mul, mul_assoc]

theorem cb_eq (m : ℕ) :
    Nat.centralBinom (m + 1) * (m + 1).factorial = 2 ^ (m + 1) * (2 * m + 1).doubleFactorial := by
  have h := Nat.choose_mul_factorial_mul_factorial (show m + 1 ≤ 2 * (m + 1) by omega)
  rw [show 2 * (m + 1) - (m + 1) = m + 1 by omega, fact_even, ← Nat.centralBinom_eq_two_mul_choose] at h
  have hp : 0 < (m + 1).factorial := Nat.factorial_pos _
  apply Nat.eq_of_mul_eq_mul_right hp
  linarith [h]

theorem meijer : ∀ n : ℕ, 2 ≤ n →
    a n = (-1) * A120778 (n - 2) * A000165 (n - 2) * A049606 (n - 1) := by
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show m + 2 - 2 = m by omega, show m + 2 - 1 = m + 1 by omega]
  obtain ⟨v, o, ho, hk⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.factorial_ne_zero (m + 1))
  set D := (2 * m + 1).doubleFactorial with hDdef
  have hDo : Odd D := odd_df m
  set B := Nat.centralBinom (m + 1) with hBdef
  have hcb : B * (2 ^ v * o) = 2 ^ (m + 1) * D := by rw [← hk]; exact cb_eq m
  have hv : v ≤ m + 1 := by
    by_contra hlt
    obtain ⟨u, hu⟩ : ∃ u, v = m + 1 + (u + 1) := ⟨v - (m + 2), by omega⟩
    have h1 : 2 ^ (m + 1) * (B * 2 ^ (u + 1) * o) = 2 ^ (m + 1) * D := by
      rw [← hcb, hu, pow_add]; ring
    have h2 := Nat.eq_of_mul_eq_mul_left (by positivity) h1
    have : Even D := by
      rw [← h2, pow_succ]
      exact ((even_two.mul_left _).mul_left _).mul_right _
    exact (Nat.not_even_iff_odd.mpr hDo) this
  obtain ⟨w, hw⟩ : ∃ w, m + 1 = v + w := ⟨m + 1 - v, by omega⟩
  have hBo : B * o = 2 ^ w * D := by
    have : 2 ^ v * (B * o) = 2 ^ v * (2 ^ w * D) := by
      rw [show 2 ^ v * (2 ^ w * D) = 2 ^ (m + 1) * D by rw [hw, pow_add]; ring, ← hcb]; ring
    exact Nat.eq_of_mul_eq_mul_left (by positivity) this
  have hdvd : 2 ^ w ∣ B := by
    have hcop : Nat.Coprime (2 ^ w) o := Nat.Coprime.pow_left w (Nat.coprime_two_left.mpr ho)
    exact hcop.dvd_of_dvd_mul_right ⟨D, hBo⟩
  obtain ⟨B', hB'⟩ := hdvd
  have hB'o : B' * o = D := by
    have : 2 ^ w * (B' * o) = 2 ^ w * D := by rw [← hBo, hB']; ring
    exact Nat.eq_of_mul_eq_mul_left (by positivity) this
  have hB'odd : Odd B' := (Nat.odd_mul.mp (hB'o ▸ hDo)).1
  -- the sum as a fraction M / 2 ^ (m + v) in lowest terms
  set M : ℤ := 2 ^ (m + 1 + v) - B'
  have hMo : Odd M := by
    have he : Even ((2 : ℤ) ^ (m + 1 + v)) := (Int.even_pow.mpr ⟨even_two, by omega⟩)
    have : Odd (B' : ℤ) := by exact_mod_cast hB'odd
    exact Even.sub_odd he this
  have hs : ∑ k ∈ range (m + 1), ((Nat.choose (2 * k) k : ℚ) / (k + 1) / 4 ^ k) =
      (M : ℚ) / ((2 ^ (m + v) : ℤ) : ℚ) := by
    rw [sum_closed, ← hBdef, hB']
    have h4 : (4 : ℚ) ^ (m + 1) = 2 ^ (m + v) * 2 ^ w * 2 := by
      rw [show (4 : ℚ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add, ← pow_succ]
      congr 1; omega
    rw [h4]
    simp only [M]
    push_cast
    rw [show m + 1 + v = (m + v) + 1 by omega, pow_succ]
    field_simp
  have hnum : A120778 m = M := by
    unfold A120778
    rw [hs]
    apply Rat.num_div_eq_of_coprime (by positivity)
    rw [Int.natAbs_pow]
    exact Nat.Coprime.pow_right _ (Nat.coprime_two_right.mpr (Int.natAbs_odd.mpr hMo))
  have hden : A049606 (m + 1) = o := by
    unfold A049606
    have : (2 : ℚ) ^ (m + 1) / ((m + 1).factorial : ℚ) = ((2 ^ w : ℤ) : ℚ) / ((o : ℤ) : ℚ) := by
      rw [hk, hw]
      push_cast
      have : (o : ℚ) ≠ 0 := by exact_mod_cast ho.pos.ne'
      field_simp
      ring
    rw [this]
    apply Rat.den_div_eq_of_coprime (by exact_mod_cast ho.pos)
    rw [Int.natAbs_pow]
    exact Nat.Coprime.pow_left _ (Nat.coprime_two_left.mpr ho)
  rw [hnum, hden, herzog (m + 2) hn, show 2 * (m + 2) - 3 = 2 * m + 1 by omega,
    show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, fact_odd, hk]
  unfold A000165
  simp only [M]
  have hz : ((B' : ℤ) * o) = D := by exact_mod_cast hB'o
  rw [← hDdef]
  push_cast
  linear_combination (-(2 ^ m * (m.factorial : ℤ))) * hz

end C2A160481

theorem OMA.solution : type_of% @OMA.S_oeis_a160481_c2.main :=
  ⟨C2A160481.herzog, C2A160481.meijer⟩
