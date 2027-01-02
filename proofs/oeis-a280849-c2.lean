import OMAStatements.S_oeis_a280849_c2
import Mathlib

/-! Everything from here to the line "New part" is copied from the merged parent proof
`proofs/oeis-a280849.lean` (upstream main), only renamed to the `-c2` statement (lemma prefix
`OMA.a280849_` became `OMA.a280849c2_`); its final theorem, renamed
`OMA.a280849c2_parent_main`, proves conjunct 1. Neither parent file names a handle; the PR that
filed the proof now on main was not found. -/

open OMA.S_oeis_a280849_c2
theorem OMA.a280849c2_row (j : ℕ) :
    srsRowLen j * (srsRowLen j + 1) ≤ 2 * j ∧ 2 * j < (srsRowLen j + 1) * (srsRowLen j + 2) := by
  unfold srsRowLen
  have h1 := Nat.sqrt_le' (8 * j + 1)
  have h2 := Nat.lt_succ_sqrt' (8 * j + 1)
  generalize Nat.sqrt (8 * j + 1) = s at h1 h2
  have hs1 : 1 ≤ s := by
    rcases Nat.eq_zero_or_pos s with h | h
    · subst h
      simp at h2
    · exact h
  obtain ⟨r, hr⟩ : ∃ r, r = (s - 1) / 2 := ⟨_, rfl⟩
  rw [← hr]
  have a1 : 2 * r + 1 ≤ s := by omega
  have a2 : s + 1 ≤ 2 * r + 3 := by omega
  have b1 := Nat.mul_le_mul a1 a1
  have b2 := Nat.mul_le_mul a2 a2
  simp only [Nat.succ_eq_add_one] at h2
  constructor <;> nlinarith

theorem OMA.a280849c2_le (j i : ℕ) : i ≤ srsRowLen j ↔ i * (i + 1) ≤ 2 * j := by
  obtain ⟨h1, h2⟩ := OMA.a280849c2_row j
  constructor
  · intro h
    have := Nat.mul_le_mul h (Nat.succ_le_succ h)
    simp only [Nat.succ_eq_add_one] at this
    linarith
  · intro h
    by_contra hc
    have hc' : srsRowLen j + 1 ≤ i := by omega
    have := Nat.mul_le_mul hc' (Nat.succ_le_succ hc')
    simp at this
    linarith

theorem OMA.a280849c2_N (j : ℕ) (hj : 1 ≤ j) :
    ((Finset.Icc 1 (srsRowLen j)).filter (fun i => i % 2 = 0 ∧ i ∣ (j - i / 2))).card =
      (j.divisors.filter (fun h => ¬ (2 * h ∣ j) ∧ 2 * h * h < j)).card := by
  apply Finset.card_nbij' (fun i => i / 2) (fun h => 2 * h)
  · intro i hi
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors, OMA.a280849c2_le] at hi ⊢
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hi
    obtain ⟨h, rfl⟩ : ∃ h, i = 2 * h := ⟨i / 2, by omega⟩
    have hh : 1 ≤ h := by omega
    rw [show 2 * h / 2 = h by omega] at h4 ⊢
    have hle : h ≤ j := by nlinarith
    obtain ⟨t, ht⟩ := h4
    have hj' : j = h * (2 * t + 1) := by
      have : j = (j - h) + h := by omega
      rw [this, ht]
      ring
    refine ⟨⟨Dvd.intro _ hj'.symm, by omega⟩, ?_, by nlinarith⟩
    rintro ⟨s, hs⟩
    have : h * (2 * t + 1) = h * (2 * s) := by rw [← hj', hs]; ring
    have := Nat.eq_of_mul_eq_mul_left hh this
    omega
  · intro h hh
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors, OMA.a280849c2_le] at hh ⊢
    obtain ⟨⟨⟨c, rfl⟩, h0⟩, h3, h4⟩ := hh
    have hh1 : 1 ≤ h := by
      rcases Nat.eq_zero_or_pos h with h' | h'
      · subst h'; simp at h0
      · exact h'
    have hc : 2 * h < c := by
      have : h * (2 * h) < h * c := by linarith
      exact Nat.lt_of_mul_lt_mul_left this
    obtain ⟨t, ht | ht⟩ := Nat.even_or_odd' c
    · exfalso
      apply h3
      exact ⟨t, by rw [ht]; ring⟩
    · refine ⟨⟨by omega, by nlinarith⟩, by omega, ?_⟩
      rw [show 2 * h / 2 = h by omega]
      refine ⟨t, ?_⟩
      rw [ht]
      have : h * (2 * t + 1) = 2 * h * t + h := by ring
      omega
  · intro i hi
    simp at hi
    show 2 * (i / 2) = i
    omega
  · intro h _
    show 2 * h / 2 = h
    omega


theorem OMA.a280849c2_O2 (j : ℕ) (hj : 1 ≤ j) :
    (j.divisors.filter (fun h => ¬ (2 * h ∣ j) ∧ 2 * h * h < j)).card =
      (j.divisors.filter (fun d => d % 2 = 1 ∧ 2 * j < d ^ 2)).card := by
  apply Finset.card_nbij' (fun h => j / h) (fun q => j / q)
  · intro h hh
    simp at hh ⊢
    obtain ⟨⟨⟨c, rfl⟩, h0⟩, h3, h4⟩ := hh
    have hh1 : 1 ≤ h := by
      rcases Nat.eq_zero_or_pos h with h' | h'
      · subst h'; simp at h0
      · exact h'
    rw [Nat.mul_div_cancel_left c hh1]
    have hc : 2 * h < c := by
      have : h * (2 * h) < h * c := by linarith
      exact Nat.lt_of_mul_lt_mul_left this
    refine ⟨⟨Dvd.intro_left h rfl, h0⟩, ?_, by rw [pow_two]; nlinarith⟩
    obtain ⟨t, ht | ht⟩ := Nat.even_or_odd' c
    · exfalso
      apply h3
      exact ⟨t, by rw [ht]; ring⟩
    · omega
  · intro q hq
    simp at hq ⊢
    obtain ⟨⟨⟨h, rfl⟩, h0⟩, h3, h4⟩ := hq
    have hq1 : 1 ≤ q := by
      rcases Nat.eq_zero_or_pos q with h' | h'
      · subst h'; simp at h0
      · exact h'
    rw [Nat.mul_div_cancel_left h hq1]
    rw [pow_two] at h4
    have hc : 2 * h < q := by
      have : q * (2 * h) < q * q := by linarith
      exact Nat.lt_of_mul_lt_mul_left this
    refine ⟨⟨Dvd.intro_left q rfl, h0⟩, ?_, by nlinarith⟩
    rintro ⟨s, hs⟩
    have hh1 : 1 ≤ h := by
      rcases Nat.eq_zero_or_pos h with h' | h'
      · subst h'; simp at h0
      · exact h'
    have : h * q = h * (2 * s) := by rw [mul_comm h q, hs]; ring
    have := Nat.eq_of_mul_eq_mul_left hh1 this
    omega
  · intro h hh
    simp at hh
    obtain ⟨⟨⟨c, rfl⟩, h0⟩, -, -⟩ := hh
    have hh1 : 1 ≤ h := by
      rcases Nat.eq_zero_or_pos h with h' | h'
      · subst h'; simp at h0
      · exact h'
    have hc1 : 1 ≤ c := by
      rcases Nat.eq_zero_or_pos c with h' | h'
      · subst h'; simp at h0
      · exact h'
    show h * c / (h * c / h) = h
    rw [Nat.mul_div_cancel_left c hh1, Nat.mul_div_cancel h hc1]
  · intro q hq
    simp at hq
    obtain ⟨⟨⟨c, rfl⟩, h0⟩, -, -⟩ := hq
    have hh1 : 1 ≤ q := by
      rcases Nat.eq_zero_or_pos q with h' | h'
      · subst h'; simp at h0
      · exact h'
    have hc1 : 1 ≤ c := by
      rcases Nat.eq_zero_or_pos c with h' | h'
      · subst h'; simp at h0
      · exact h'
    show q * c / (q * c / q) = q
    rw [Nat.mul_div_cancel_left c hh1, Nat.mul_div_cancel q hc1]

theorem OMA.a280849c2_eq (k : ℕ) (hk : 1 ≤ k) : srsNumEquidistantSubpartPairs k = numOddDivisorsGtSqrt2 k := by
  unfold srsNumEquidistantSubpartPairs numOddDivisorsGtSqrt2
  rw [← OMA.a280849c2_O2 k hk, ← OMA.a280849c2_N k hk]
  congr 1
  apply Finset.filter_congr
  intro i _
  unfold a237048
  by_cases h1 : i % 2 = 1
  · have h0 : ¬ (i % 2 = 0) := by omega
    simp [h1, h0]
  · have h0 : i % 2 = 0 := by omega
    by_cases hd : i ∣ (k - i / 2) <;> simp [h1, h0, hd]

theorem OMA.a280849c2_parent_main : ∀ j k : ℕ, 1 ≤ j → T j k = T_srs j k := by
  intro j k hj
  have hp : (fun n => 1 ≤ n ∧ numOddDivisorsGtSqrt2 n = k) =
      (fun n => 1 ≤ n ∧ srsNumEquidistantSubpartPairs n = k) := by
    funext n
    apply propext
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, by rw [OMA.a280849c2_eq n h1, h2]⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, by rw [← OMA.a280849c2_eq n h1, h2]⟩
  unfold T T_srs
  rw [hp]

/-! New part: every column of the array is infinite (powers of 2 for column 0, `p^(2k)` for odd
primes `p` in column `k >= 1`), so `T` is a bijection from `{j >= 1} × ℕ` onto the positive
integers, and the antidiagonal reading is a bijection from the positive integers onto the
cells `{j >= 1} × ℕ`. -/

namespace OMA.A280849C2New

abbrev P (k : ℕ) : ℕ → Prop := fun n => 1 ≤ n ∧ numOddDivisorsGtSqrt2 n = k

lemma num_two_pow (m : ℕ) : numOddDivisorsGtSqrt2 (2 ^ m) = 0 := by
  unfold numOddDivisorsGtSqrt2
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro d hd ⟨hodd, hlt⟩
  have hd' : d ∣ 2 ^ m := Nat.dvd_of_mem_divisors hd
  have hcop : Nat.Coprime d (2 ^ m) := by
    apply Nat.Coprime.pow_right
    rw [Nat.coprime_two_right]
    exact Nat.odd_iff.mpr hodd
  have h1 : d = 1 := Nat.Coprime.eq_one_of_dvd hcop hd'
  subst h1
  have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  simp at hlt <;> omega

lemma num_prime_pow (p k : ℕ) (hp : p.Prime) (h3 : 3 ≤ p) :
    numOddDivisorsGtSqrt2 (p ^ (2 * k)) = k := by
  unfold numOddDivisorsGtSqrt2
  rw [Nat.divisors_prime_pow hp, Finset.filter_map, Finset.card_map]
  have hodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h
    · omega
    · exact h
  have hpos : 0 < p ^ (2 * k) := pow_pos hp.pos _
  have hset : (Finset.range (2 * k + 1)).filter
      ((fun d => d % 2 = 1 ∧ 2 * p ^ (2 * k) < d ^ 2) ∘
        (⟨(p ^ ·), Nat.pow_right_injective hp.two_le⟩ : ℕ ↪ ℕ)) =
      Finset.Ico (k + 1) (2 * k + 1) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, Function.comp_apply,
      Function.Embedding.coeFn_mk]
    have hpi : p ^ i % 2 = 1 := by rw [Nat.pow_mod, hodd, one_pow]; norm_num
    rw [← pow_mul, mul_comm i 2]
    constructor
    · rintro ⟨hi, -, hlt⟩
      refine ⟨?_, hi⟩
      by_contra hki
      have : p ^ (2 * i) ≤ p ^ (2 * k) := Nat.pow_le_pow_right hp.pos (by omega)
      omega
    · rintro ⟨hki, hi⟩
      refine ⟨hi, hpi, ?_⟩
      have h1 : p ^ (2 * k + 2) ≤ p ^ (2 * i) := Nat.pow_le_pow_right hp.pos (by omega)
      have h2 : p ^ (2 * k + 2) = p ^ (2 * k) * (p * p) := by ring
      have h3' : 9 ≤ p * p := Nat.mul_le_mul h3 h3
      have h4 : p ^ (2 * k) * 9 ≤ p ^ (2 * k) * (p * p) := Nat.mul_le_mul_left _ h3'
      omega
  rw [hset]
  simp
  omega

lemma lt_two_pow' (N : ℕ) : N < 2 ^ N := by
  induction N with
  | zero => simp
  | succ n ih => rw [pow_succ]; omega

lemma infinite_col (k : ℕ) : (setOf (P k)).Infinite := by
  apply Set.infinite_of_not_bddAbove
  rintro ⟨N, hN⟩
  rcases k with _ | k
  · have h := hN (show 2 ^ N ∈ setOf (P 0) from ⟨Nat.one_le_two_pow, num_two_pow N⟩)
    have := lt_two_pow' N
    omega
  · obtain ⟨p, hpN, hp⟩ := Nat.exists_infinite_primes (N + 3)
    have hmem : p ^ (2 * (k + 1)) ∈ setOf (P (k + 1)) :=
      ⟨Nat.one_le_pow _ _ hp.pos, num_prime_pow p (k + 1) hp (by omega)⟩
    have h := hN hmem
    have : p ≤ p ^ (2 * (k + 1)) := Nat.le_self_pow (by omega) p
    omega

lemma T_eq (j k : ℕ) : T j k = Nat.nth (P k) (j - 1) := rfl

lemma T_spec (j k : ℕ) : P k (T j k) := Nat.nth_mem_of_infinite (infinite_col k) _

lemma T_inj {j k j' k' : ℕ} (hj : 1 ≤ j) (hj' : 1 ≤ j') (h : T j k = T j' k') :
    j = j' ∧ k = k' := by
  have hk : k = k' := by
    have h1 := (T_spec j k).2
    have h2 := (T_spec j' k').2
    rw [h] at h1
    omega
  subst hk
  rw [T_eq, T_eq] at h
  have := Nat.nth_injective (infinite_col k) h
  omega

lemma T_surj (n : ℕ) (hn : 1 ≤ n) :
    ∃ j, 1 ≤ j ∧ T j (numOddDivisorsGtSqrt2 n) = n := by
  refine ⟨Nat.count (P (numOddDivisorsGtSqrt2 n)) n + 1, by omega, ?_⟩
  rw [T_eq, Nat.add_sub_cancel]
  exact Nat.nth_count (p := P (numOddDivisorsGtSqrt2 n)) ⟨hn, rfl⟩

lemma tri_even (t : ℕ) : 2 * (t * (t + 1) / 2) = t * (t + 1) :=
  Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self t)

lemma row_bounds (q : ℕ) :
    srsRowLen q * (srsRowLen q + 1) ≤ 2 * q ∧
      2 * q < (srsRowLen q + 1) * (srsRowLen q + 1 + 1) := by
  constructor
  · exact (OMA.a280849c2_le q (srsRowLen q)).mp le_rfl
  · by_contra h
    have := (OMA.a280849c2_le q (srsRowLen q + 1)).mpr (by omega)
    omega

lemma place_le (q : ℕ) :
    srsRowLen q * (srsRowLen q + 1) / 2 ≤ q ∧
      q - srsRowLen q * (srsRowLen q + 1) / 2 ≤ srsRowLen q := by
  obtain ⟨h1, h2⟩ := row_bounds q
  have he := tri_even (srsRowLen q)
  have hx : (srsRowLen q + 1) * (srsRowLen q + 1 + 1) =
      srsRowLen q * (srsRowLen q + 1) + 2 * srsRowLen q + 2 := by ring
  rw [hx] at h2
  generalize srsRowLen q * (srsRowLen q + 1) = u at *
  generalize srsRowLen q = t at *
  omega

lemma rowLen_eq (t k : ℕ) (hk : k ≤ t) : srsRowLen (t * (t + 1) / 2 + k) = t := by
  have he := tri_even t
  apply le_antisymm
  · by_contra h
    have h1 := (OMA.a280849c2_le (t * (t + 1) / 2 + k) (t + 1)).mp (by omega)
    have hx : (t + 1) * (t + 1 + 1) = t * (t + 1) + 2 * t + 2 := by ring
    rw [hx] at h1
    generalize t * (t + 1) = u at *
    omega
  · apply (OMA.a280849c2_le (t * (t + 1) / 2 + k) t).mpr
    generalize t * (t + 1) = u at *
    omega

theorem perm :
    (∀ m m' : ℕ, 1 ≤ m → 1 ≤ m' → a m = a m' → m = m') ∧
      (∀ m : ℕ, 1 ≤ m → 1 ≤ a m) ∧
      (∀ n : ℕ, 1 ≤ n → ∃ m : ℕ, 1 ≤ m ∧ a m = n) := by
  refine ⟨?_, ?_, ?_⟩
  · intro m m' hm hm' h
    unfold a at h
    have hq := place_le (m - 1)
    have hq' := place_le (m' - 1)
    obtain ⟨h1, h2⟩ := T_inj (by omega) (by omega) h
    have ht : srsRowLen (m - 1) = srsRowLen (m' - 1) := by omega
    rw [ht] at h2 hq
    omega
  · intro m _
    exact (T_spec _ _).1
  · intro n hn
    obtain ⟨j, hj, hT⟩ := T_surj n hn
    set k := numOddDivisorsGtSqrt2 n
    refine ⟨(j - 1 + k) * (j - 1 + k + 1) / 2 + k + 1, by omega, ?_⟩
    unfold a
    have hq : (j - 1 + k) * (j - 1 + k + 1) / 2 + k + 1 - 1 =
        (j - 1 + k) * (j - 1 + k + 1) / 2 + k := by omega
    rw [hq, rowLen_eq (j - 1 + k) k (by omega)]
    have hi : (j - 1 + k) * (j - 1 + k + 1) / 2 + k - (j - 1 + k) * (j - 1 + k + 1) / 2 = k := by
      omega
    rw [hi, show j - 1 + k + 1 - k = j by omega]
    exact hT

end OMA.A280849C2New

theorem OMA.solution : type_of% @OMA.S_oeis_a280849_c2.main :=
  ⟨OMA.a280849c2_parent_main, OMA.A280849C2New.perm⟩
