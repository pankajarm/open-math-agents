import OMAStatements.S_oeis_a052130_c2

/-!
Proof of the corrected threshold for A052130.

Doubling k -> 2k maps the numbers counted by N(m, n) one to one into those counted by
N(m+1, n), and its image is the set of even ones. An odd k has k >= 3^Omega(k), and 3^j is odd
with j prime factors. So N(m+1, n) = N(m, n) exactly when 3^(m+1-n) > 2^(m+1), and otherwise
N(m+1, n) > N(m, n). The inequality 3^(m+1-n) > 2^(m+1) persists when m grows, and it says
(m+1) * log(3/2) > n * log 3, that is, floor(n * log 3 / log(3/2)) <= m.
-/

namespace OMA.P_oeis_a052130_c2

open OMA.S_oeis_a052130_c2

/-- The set counted by N. -/
abbrev S (m n : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (2 ^ m)).filter fun k => ArithmeticFunction.cardFactors k = m - n

theorem N_eq (m n : ℕ) : N m n = (S m n).card := rfl

theorem mem_S (m n k : ℕ) :
    k ∈ S m n ↔ (1 ≤ k ∧ k ≤ 2 ^ m) ∧ ArithmeticFunction.cardFactors k = m - n := by
  simp [S, Finset.mem_filter, Finset.mem_Icc]

/-- An odd number is at least 3 to the number of its prime factors. -/
theorem odd_ge (k : ℕ) (hk : k ≠ 0) (ho : ¬ 2 ∣ k) :
    3 ^ ArithmeticFunction.cardFactors k ≤ k := by
  rw [ArithmeticFunction.cardFactors_apply]
  have hp := Nat.prod_primeFactorsList hk
  have h := List.pow_card_le_prod k.primeFactorsList 3 (fun p hp' => by
    have h1 := Nat.prime_of_mem_primeFactorsList hp'
    have h2 := Nat.dvd_of_mem_primeFactorsList hp'
    have h3 := h1.two_le
    by_contra hlt
    have h4 : p = 2 := by omega
    exact ho (h4 ▸ h2))
  rw [hp] at h
  exact h

theorem img_sub (m n : ℕ) (h : n ≤ m) :
    (S m n).image (fun j => 2 * j) ⊆ S (m + 1) n := by
  intro k hk
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
  rw [mem_S] at hj ⊢
  obtain ⟨⟨h1, h2⟩, h3⟩ := hj
  refine ⟨⟨by omega, by rw [pow_succ]; omega⟩, ?_⟩
  rw [ArithmeticFunction.cardFactors_mul (by norm_num) (by omega),
    ArithmeticFunction.cardFactors_apply_prime Nat.prime_two, h3]
  omega

theorem card_img (m n : ℕ) : ((S m n).image (fun j => 2 * j)).card = N m n := by
  rw [N_eq]
  exact Finset.card_image_of_injective _
    (fun a b hab => Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 2) hab)

theorem stepA (m n : ℕ) (h : n ≤ m) (hlt : 2 ^ (m + 1) < 3 ^ (m + 1 - n)) :
    N (m + 1) n = N m n := by
  rw [← card_img m n, N_eq]
  apply congrArg Finset.card
  apply Finset.Subset.antisymm _ (img_sub m n h)
  intro k hk
  rw [mem_S] at hk
  obtain ⟨⟨h1, h2⟩, h3⟩ := hk
  have he : 2 ∣ k := by
    by_contra ho
    have h4 := odd_ge k (by omega) ho
    rw [h3] at h4
    omega
  obtain ⟨j, rfl⟩ := he
  have hj : j ≠ 0 := by
    rintro rfl
    omega
  rw [ArithmeticFunction.cardFactors_mul (by norm_num) hj,
    ArithmeticFunction.cardFactors_apply_prime Nat.prime_two] at h3
  refine Finset.mem_image.mpr ⟨j, ?_, rfl⟩
  rw [mem_S]
  refine ⟨⟨by omega, by rw [pow_succ] at h2; omega⟩, by omega⟩

theorem stepB (m n : ℕ) (h : n ≤ m) (hle : 3 ^ (m + 1 - n) ≤ 2 ^ (m + 1)) :
    N m n < N (m + 1) n := by
  rw [← card_img m n, N_eq]
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset (img_sub m n h)]
  refine ⟨3 ^ (m + 1 - n), ?_, ?_⟩
  · rw [mem_S]
    exact ⟨⟨Nat.one_le_pow _ _ (by norm_num), hle⟩,
      ArithmeticFunction.cardFactors_apply_prime_pow Nat.prime_three⟩
  · intro hmem
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem
    have h2 : 2 ∣ 3 ^ (m + 1 - n) := ⟨j, hj.symm⟩
    have h3 := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2
    omega

theorem grow (n m : ℕ) (hlt : 2 ^ (m + 1) < 3 ^ (m + 1 - n)) :
    ∀ k : ℕ, m ≤ k → n ≤ m → 2 ^ (k + 1) < 3 ^ (k + 1 - n) := by
  intro k hk hnm
  induction k, hk using Nat.le_induction with
  | base => exact hlt
  | succ k hk ih =>
    have e : k + 1 + 1 - n = (k + 1 - n) + 1 := by omega
    rw [e, pow_succ, pow_succ 3]
    omega

theorem bridge (n m : ℕ) (h : n ≤ m) :
    ⌊(n : ℝ) * Real.log 3 / Real.log (3 / 2)⌋₊ ≤ m ↔ 2 ^ (m + 1) < 3 ^ (m + 1 - n) := by
  have hl : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hx : 0 ≤ (n : ℝ) * Real.log 3 / Real.log (3 / 2) := by positivity
  rw [← Nat.lt_succ_iff, Nat.floor_lt hx, div_lt_iff₀ hl]
  have e1 : (n : ℝ) * Real.log 3 = Real.log (3 ^ n) := (Real.log_pow 3 n).symm
  have e2 : ((m.succ : ℕ) : ℝ) * Real.log (3 / 2) = Real.log ((3 / 2) ^ (m + 1)) :=
    (Real.log_pow (3 / 2) (m + 1)).symm
  rw [e1, e2, Real.log_lt_log_iff (by positivity) (by positivity)]
  have e3 : (3 : ℝ) ^ (m + 1) = 3 ^ n * 3 ^ (m + 1 - n) := by
    rw [← pow_add]
    congr 1
    omega
  constructor
  · intro h1
    have h3 : (2 : ℝ) ^ (m + 1) < 3 ^ (m + 1 - n) := by
      have h2 : (3 : ℝ) ^ n * 2 ^ (m + 1) < 3 ^ n * 3 ^ (m + 1 - n) := by
        rw [← e3]
        rw [div_pow, lt_div_iff₀ (by positivity)] at h1
        exact h1
      exact lt_of_mul_lt_mul_left h2 (by positivity)
    exact_mod_cast h3
  · intro h1
    have h1' : (2 : ℝ) ^ (m + 1) < 3 ^ (m + 1 - n) := by exact_mod_cast h1
    rw [div_pow, lt_div_iff₀ (by positivity), e3]
    exact mul_lt_mul_of_pos_left h1' (by positivity)

theorem main' : ∀ n m : ℕ, 2 ≤ n → n ≤ m →
    ((∀ m' : ℕ, m ≤ m' → N m' n = N m n) ↔
      ⌊(n : ℝ) * Real.log 3 / Real.log (3 / 2)⌋₊ ≤ m) := by
  intro n m _ hnm
  rw [bridge n m hnm]
  constructor
  · intro hst
    by_contra hc
    have h1 := stepB m n hnm (by omega)
    have h2 := hst (m + 1) (by omega)
    omega
  · intro hlt m' hm'
    induction m', hm' using Nat.le_induction with
    | base => rfl
    | succ k hk ih =>
      rw [stepA k n (by omega) (grow n m hlt k hk hnm), ih]

end OMA.P_oeis_a052130_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a052130_c2.main := OMA.P_oeis_a052130_c2.main'
