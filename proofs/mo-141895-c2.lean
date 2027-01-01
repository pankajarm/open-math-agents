import OMAStatements.S_mo_141895_c2
import Mathlib

namespace PA141895
open Polynomial OMA.S_mo_141895_c2

lemma qsr_iff_coeff {m : ℚ} {n : ℕ} {k : ℚ[X]} (hm : m ≠ 0) (hk : k.natDegree ≤ 2 * n) :
    IsQuasiSelfReciprocal m n k ↔ ∀ i ≤ n, k.coeff (n - i) = m ^ i * k.coeff (n + i) := by
  let r : ℚ[X] := ∑ i ∈ Finset.range (2 * n + 1), C (k.coeff i * m ^ i) * X ^ (2 * n - i)
  have hr : ∀ t : ℚ, t ≠ 0 → r.eval t = k.eval (m / t) * t ^ (2 * n) := by
    intro t ht
    rw [eval_eq_sum_range' (Nat.lt_succ_of_le hk), Finset.sum_mul, eval_finsetSum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ 2 * n := by simpa [Nat.lt_succ_iff] using hi
    have : t ^ (2 * n) = t ^ (2 * n - i) * t ^ i := by rw [← pow_add, Nat.sub_add_cancel hi']
    rw [this, div_pow]
    simp only [eval_mul, eval_C, eval_pow, eval_X]
    field_simp
  have hrc : ∀ j ≤ 2 * n, r.coeff j = k.coeff (2 * n - j) * m ^ (2 * n - j) := by
    intro j hj
    simp only [r, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
    rw [Finset.sum_eq_single (2 * n - j)]
    · rw [if_pos (by omega)]; ring
    · intro i hi hne
      rw [if_neg, mul_zero]
      have := Finset.mem_range.1 hi
      omega
    · intro h; exact absurd (Finset.mem_range.2 (by omega)) h
  have hrd : ∀ j, 2 * n < j → r.coeff j = 0 := by
    intro j hj
    simp only [r, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [if_neg (by omega), mul_zero]
  have h1 : IsQuasiSelfReciprocal m n k ↔ C (m ^ n) * k = r := by
    constructor
    · intro h
      refine Polynomial.eq_of_infinite_eval_eq _ _ ((Set.finite_singleton (0 : ℚ)).infinite_compl.mono ?_)
      intro t ht
      have ht : t ≠ 0 := by simpa using ht
      change eval t _ = eval t _
      rw [hr t ht, eval_mul, eval_C, h t ht, mul_div_cancel₀ _ (pow_ne_zero n hm)]
    · intro h t ht
      rw [← hr t ht, ← h, eval_mul, eval_C, mul_div_cancel_left₀ _ (pow_ne_zero n hm)]
  rw [h1]
  constructor
  · intro h i hi
    have h2 := congrArg (fun q : ℚ[X] => q.coeff (n - i)) h
    simp only [coeff_C_mul] at h2
    rw [hrc _ (by omega), show 2 * n - (n - i) = n + i by omega, pow_add] at h2
    exact mul_left_cancel₀ (pow_ne_zero n hm) (by rw [h2]; ring)
  · intro h
    ext j
    rw [coeff_C_mul]
    rcases lt_or_ge (2 * n) j with hj | hj
    · rw [hrd j hj, coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
    rw [hrc j hj]
    rcases le_total j n with hj' | hj'
    · have h2 := h (n - j) (by omega)
      rw [show n - (n - j) = j by omega, show n + (n - j) = 2 * n - j by omega] at h2
      rw [h2, show 2 * n - j = n + (n - j) by omega, pow_add]; ring
    · have h2 := h (j - n) (by omega)
      rw [show n - (j - n) = 2 * n - j by omega, show n + (j - n) = j by omega] at h2
      rw [h2, show m ^ n = m ^ (j - n) * m ^ (2 * n - j) by rw [← pow_add]; congr 1; omega]
      ring

lemma qsr_term {m : ℚ} (hm : m ≠ 0) (n j : ℕ) (hj : j ≤ n) :
    IsQuasiSelfReciprocal m n (X ^ (n - j) * (X ^ 2 + C m) ^ j) := by
  intro t ht
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [show j + i - j = i by omega]
  simp only [eval_mul, eval_pow, eval_add, eval_X, eval_C]
  have e1 : t = m / t * t ^ 2 / m := by field_simp
  have e2 : t ^ 2 + m = ((m / t) ^ 2 + m) * t ^ 2 / m := by field_simp; ring
  calc t ^ i * (t ^ 2 + m) ^ j = (m / t * t ^ 2 / m) ^ i * (((m / t) ^ 2 + m) * t ^ 2 / m) ^ j := by
        rw [← e1, ← e2]
    _ = _ := by
        rw [div_pow, div_pow, mul_pow (m / t), mul_pow ((m / t) ^ 2 + m), pow_mul, pow_add, pow_add,
          div_mul_div_comm]
        congr 1 <;> ring

lemma qsr_sum {m : ℚ} (hm : m ≠ 0) (n : ℕ) (g : ℕ → ℚ) : IsQuasiSelfReciprocal m n
    (∑ j ∈ Finset.range (n + 1), C (g j) * X ^ (n - j) * (X ^ 2 + C m) ^ j) := by
  intro t ht
  rw [eval_finsetSum, eval_finsetSum, Finset.sum_mul, Finset.sum_div]
  refine Finset.sum_congr rfl fun j hj => ?_
  have h := qsr_term hm n j (by simpa [Nat.lt_succ_iff] using hj) t ht
  rw [mul_assoc, eval_C_mul, eval_C_mul, h]
  ring

lemma exists_g {m : ℚ} (hm : m ≠ 0) (n : ℕ) : ∀ k : ℚ[X], k.natDegree ≤ 2 * n →
    (∀ i ≤ n, k.coeff (n - i) = m ^ i * k.coeff (n + i)) →
    ∃ g : ℕ → ℚ, k = ∑ j ∈ Finset.range (n + 1), C (g j) * X ^ (n - j) * (X ^ 2 + C m) ^ j := by
  induction n with
  | zero =>
    intro k hk _
    refine ⟨fun _ => k.coeff 0, ?_⟩
    simpa using eq_C_of_natDegree_le_zero (by simpa using hk)
  | succ n ih =>
    intro k hk h
    set c := k.coeff (2 * n + 2) with hc
    have hQd : ((X ^ 2 + C m : ℚ[X]) ^ (n + 1)).natDegree = 2 * (n + 1) := by
      rw [natDegree_pow, natDegree_X_pow_add_C, mul_comm]
    have hQ1 : ((X ^ 2 + C m : ℚ[X]) ^ (n + 1)).coeff (2 * n + 2) = 1 := by
      have : ((X ^ 2 + C m : ℚ[X]) ^ (n + 1)).Monic := (monic_X_pow_add_C m two_ne_zero).pow _
      rw [Monic, leadingCoeff, hQd] at this
      exact this
    have hQ := (qsr_iff_coeff hm hQd.le).1 (by simpa using qsr_term hm (n + 1) (n + 1) le_rfl)
    set k' : ℚ[X] := k - C c * (X ^ 2 + C m) ^ (n + 1) with hk'
    have h' : ∀ i ≤ n + 1, k'.coeff (n + 1 - i) = m ^ i * k'.coeff (n + 1 + i) := by
      intro i hi
      rw [hk', coeff_sub, coeff_sub, coeff_C_mul, coeff_C_mul, h i hi, hQ i hi]; ring
    have htop : k'.coeff (2 * n + 2) = 0 := by
      rw [hk', coeff_sub, coeff_C_mul, hQ1, ← hc]; ring
    have hzero : k'.coeff 0 = 0 := by
      have := h' (n + 1) le_rfl
      rw [Nat.sub_self, show n + 1 + (n + 1) = 2 * n + 2 by omega, htop, mul_zero] at this
      exact this
    have hq : k'.divX * X = k' := by
      have := divX_mul_X_add k'
      rwa [hzero, C_0, add_zero] at this
    have hk'd : k'.natDegree ≤ 2 * (n + 1) :=
      (natDegree_sub_le _ _).trans (max_le hk ((natDegree_C_mul_le _ _).trans hQd.le))
    obtain ⟨g, hg⟩ := ih k'.divX (by
        rw [natDegree_le_iff_coeff_eq_zero]
        intro N hN
        rw [coeff_divX]
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hN) with e | e
        · rw [← e]; exact htop
        · exact coeff_eq_zero_of_natDegree_lt (by omega)) (by
        intro i hi
        rw [coeff_divX, coeff_divX, show n - i + 1 = n + 1 - i by omega, show n + i + 1 = n + 1 + i by omega]
        exact h' i (by omega))
    refine ⟨fun j => if j = n + 1 then c else g j, ?_⟩
    rw [Finset.sum_range_succ]
    have e1 : ∑ j ∈ Finset.range (n + 1),
        C (if j = n + 1 then c else g j) * X ^ (n + 1 - j) * (X ^ 2 + C m) ^ j = k'.divX * X := by
      conv_rhs => rw [hg, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj := Finset.mem_range.1 hj
      rw [if_neg (by omega), show n + 1 - j = n - j + 1 by omega, pow_succ]; ring
    rw [e1, hq, hk']
    simp

lemma kihara_eq (p q r d : ℚ) : kihara p q r d =
    C (1 / 4 * ((q ^ 3 - r ^ 3) ^ 2 - 2 * d ^ 3 * (q ^ 3 + r ^ 3) + d ^ 6)) +
    C (1 / 4 * (6 * p * ((q - r) ^ 2 * (q + r) * (q ^ 2 + q * r + r ^ 2) - d ^ 3 * (q ^ 2 + r ^ 2)))) * X ^ 3 +
    C (1 / 4 * (p ^ 2 * ((q - r) ^ 2 * (9 * (q + r) ^ 2 + 6 * (q ^ 2 + q * r + r ^ 2)) - 6 * d ^ 3 * (q + r)))) * X ^ 6 +
    C (1 / 4 * (2 * p ^ 3 * (9 * (q - r) ^ 2 * (q + r) - 2 * d ^ 3))) * X ^ 9 +
    C (1 / 4 * (9 * p ^ 4 * (q - r) ^ 2)) * X ^ 12 := by
  unfold kihara kOf
  simp only [map_mul, map_add, map_sub, map_pow, map_ofNat]
  ring

lemma kihara_deg (p q r d : ℚ) : (kihara p q r d).natDegree ≤ 2 * 6 := by
  rw [kihara_eq]; compute_degree

lemma kihara_iff {m p q r d : ℚ} (hm : m ≠ 0) (hp : p ≠ 0) :
    IsQuasiSelfReciprocal m 6 (kihara p q r d) ↔
      3 * (q - r) ^ 2 * (q + r) * (q ^ 2 + q * r + r ^ 2) - 3 * d ^ 3 * (q ^ 2 + r ^ 2) =
          m ^ 3 * p ^ 2 * (9 * (q - r) ^ 2 * (q + r) - 2 * d ^ 3) ∧
        (q ^ 3 - r ^ 3) ^ 2 - 2 * d ^ 3 * (q ^ 3 + r ^ 3) + d ^ 6 = 9 * m ^ 6 * p ^ 4 * (q - r) ^ 2 := by
  rw [qsr_iff_coeff hm (kihara_deg p q r d), kihara_eq]
  constructor
  · intro h
    have h3 := h 3 (by norm_num)
    have h6 := h 6 (by norm_num)
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_C] at h3 h6
    norm_num at h3 h6
    refine ⟨mul_left_cancel₀ hp ?_, ?_⟩ <;> linarith
  · rintro ⟨h3, h6⟩ i hi
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_C]
    interval_cases i <;> norm_num
    · linear_combination p / 2 * h3
    · linear_combination 1 / 4 * h6

end PA141895

open Polynomial OMA.S_mo_141895_c2 PA141895 in
theorem OMA.solution : type_of% @OMA.S_mo_141895_c2.main := by
  refine ⟨fun m n k hm hk => ⟨qsr_iff_coeff hm hk, fun h => exists_g hm n k hk ((qsr_iff_coeff hm hk).1 h), ?_⟩,
    fun m p q r d hm hp => kihara_iff hm hp, ?_, ?_⟩
  · rintro ⟨g, rfl⟩
    exact qsr_sum hm n g
  · rw [kihara_iff (by norm_num) (by norm_num)]; norm_num
  · intro s hs
    have hp : (9 / s ^ 3 : ℚ) ≠ 0 := div_ne_zero (by norm_num) (pow_ne_zero 3 hs)
    have e1 : (s ^ 2) ^ 3 * (9 / s ^ 3) ^ 2 = 81 := by field_simp; norm_num
    have e2 : (s ^ 2) ^ 6 * (9 / s ^ 3) ^ 4 = 6561 := by
      have : (s ^ 2) ^ 6 * (9 / s ^ 3) ^ 4 = ((s ^ 2) ^ 3 * (9 / s ^ 3) ^ 2) ^ 2 := by ring
      rw [this, e1]; norm_num
    refine ⟨(kihara_iff (pow_ne_zero 2 hs) hp).2 ⟨?_, ?_⟩, ?_, ?_⟩
    · rw [e1]; norm_num
    · rw [mul_assoc 9, e2]; norm_num
    · refine le_antisymm (kihara_deg _ _ _ _) (le_natDegree_of_ne_zero ?_)
      rw [kihara_eq]
      simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_C]
      norm_num
      exact hs
    · rw [kihara_eq]
      simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_C]
      norm_num
