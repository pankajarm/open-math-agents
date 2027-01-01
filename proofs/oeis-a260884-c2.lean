import OMAStatements.S_oeis_a260884_c2
import Mathlib

/-
Parent part (namespace Lane2A260884P, ending in Lane2A260884P.parent_thm): copied from the parent
proof proofs/oeis-a260884.lean now on the upstream default branch (git blob
c48d85bdf65bbf2bb1bd6fdc5bcbfd286ea23eaf), filed by @hafidh561 in PR 170695, which edited the proof
of @nijv (PR 75323, blob bef1d0c7). Changes: its namespace is renamed (it was inside the statement
namespace) with the new statement namespace opened, the private keyword is dropped, and its final
theorem is renamed. The count part (namespaces Lane2A260884 and Lane2A260884C) is new.
-/

namespace Lane2A260884P

open OMA.S_oeis_a260884_c2

open PowerSeries BigOperators Finset

noncomputable def q30 (N : ℕ) : ℚ :=
  (N.factorial : ℚ) *
    ∑ j ∈ range (N + 1), (coeff N (g ^ j)) / (j.factorial : ℚ)

noncomputable def q29 (f : PowerSeries ℚ) : PowerSeries ℚ :=
  mk fun k => ((k + 1 : ℕ) : ℚ) * coeff (k + 1) f

lemma q12 (f : PowerSeries ℚ) (k : ℕ) :
    coeff k (q29 f) = ((k + 1 : ℕ) : ℚ) * coeff (k + 1) f := by
  simp [q29]

lemma q13 (f h : PowerSeries ℚ) (k : ℕ) :
    coeff k (f * h) =
      ∑ i ∈ range (k + 1), coeff i f * coeff (k - i) h := by
  rw [coeff_mul]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i f * coeff j h) k

lemma q15 (f h : PowerSeries ℚ) :
    q29 (f * h) = q29 f * h + f * q29 h := by
  ext k
  simp only [q12, map_add, q13]
  have h1 :
      ∑ i ∈ range (k + 2),
          coeff i f * coeff (k + 1 - i) h * ((k + 1 : ℕ) : ℚ) =
        ∑ i ∈ range (k + 2),
          (((i : ℕ) : ℚ) * coeff i f * coeff (k + 1 - i) h +
            coeff i f * (((k + 1 - i : ℕ) : ℚ) * coeff (k + 1 - i) h)) := by
    refine sum_congr rfl fun i hi => ?_
    have hik : i ≤ k + 1 := Nat.lt_succ_iff.mp (mem_range.mp hi)
    have hcast : ((k + 1 : ℕ) : ℚ) = (i : ℚ) + ((k + 1 - i : ℕ) : ℚ) := by
      exact_mod_cast (Nat.add_sub_of_le hik).symm
    rw [hcast]
    ring
  calc
    ((k + 1 : ℕ) : ℚ) * ∑ i ∈ range (k + 2),
        coeff i f * coeff (k + 1 - i) h
      = ∑ i ∈ range (k + 2),
          coeff i f * coeff (k + 1 - i) h * ((k + 1 : ℕ) : ℚ) := by
        rw [mul_sum]
        refine sum_congr rfl fun i _ => by ring
    _ = (∑ i ∈ range (k + 2),
          ((i : ℕ) : ℚ) * coeff i f * coeff (k + 1 - i) h) +
        (∑ i ∈ range (k + 2),
          coeff i f * (((k + 1 - i : ℕ) : ℚ) * coeff (k + 1 - i) h)) := by
        rw [h1, sum_add_distrib]
    _ = (∑ i ∈ range (k + 1),
          ((i + 1 : ℕ) : ℚ) * coeff (i + 1) f * coeff (k - i) h) +
        (∑ i ∈ range (k + 1),
          coeff i f * (((k - i + 1 : ℕ) : ℚ) * coeff (k - i + 1) h)) := by
        congr 1
        · rw [sum_range_succ']
          simp
        · rw [sum_range_succ]
          simp only [Nat.sub_self, Nat.cast_zero, zero_mul, mul_zero, add_zero]
          refine sum_congr rfl fun i hi => ?_
          have hik : i ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hi)
          have hsub : k + 1 - i = k - i + 1 := by omega
          rw [hsub]

lemma q16 (f : PowerSeries ℚ) :
    ∀ j : ℕ, q29 (f ^ (j + 1)) = ((j + 1 : ℕ) : ℚ) • (q29 f * f ^ j)
  | 0 => by simp [pow_one]
  | j + 1 => by
      rw [pow_succ, q15, q16 f j, smul_mul_assoc, mul_assoc, ← pow_succ,
        mul_comm (f ^ (j + 1)) (q29 f)]
      ext k
      simp only [map_add, map_smul, smul_eq_mul]
      push_cast
      ring

lemma q35 : coeff 0 g = 0 := by
  simp [g]

lemma q1 :
    ∀ j k : ℕ, k < j → coeff k (g ^ j) = 0
  | 0, _, hk => absurd hk (Nat.not_lt_zero _)
  | j + 1, k, hk => by
      rw [pow_succ, q13]
      refine sum_eq_zero fun i hi => ?_
      have hik : i ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hi)
      by_cases h2 : k - i = 0
      · rw [h2, q35, mul_zero]
      · have h1 : i < j := by omega
        rw [q1 j i h1, zero_mul]

noncomputable def q27 : PowerSeries ℚ :=
  mk fun N =>
    ∑ j ∈ range (N + 1), (coeff N (g ^ j)) / (j.factorial : ℚ)

lemma q11 (N M : ℕ) (hNM : N ≤ M) :
    coeff N q27 =
      ∑ j ∈ range (M + 1), (coeff N (g ^ j)) / (j.factorial : ℚ) := by
  simp only [q27, coeff_mk]
  refine sum_subset (range_mono (by omega)) fun j hj hnot => ?_
  have hlt : N < j := by
    simp only [mem_range] at hj hnot
    omega
  rw [q1 j N hlt, zero_div]

lemma q14 : q29 q27 = q29 g * q27 := by
  ext N
  rw [q12, q11 (N + 1) (N + 1) le_rfl]
  rw [sum_range_succ', pow_zero, coeff_one]
  simp only [Nat.succ_ne_zero, ↓reduceIte, zero_div, add_zero]
  rw [mul_sum]
  have hstep :
      ∑ j ∈ range (N + 1),
          ((N + 1 : ℕ) : ℚ) * (coeff (N + 1) (g ^ (j + 1)) / ((j + 1).factorial : ℚ)) =
        ∑ j ∈ range (N + 1),
          coeff N (q29 g * g ^ j) / (j.factorial : ℚ) := by
    refine sum_congr rfl fun j _ => ?_
    have h1 := congr_arg (coeff N) (q16 g j)
    rw [q12, map_smul, smul_eq_mul] at h1
    rw [← mul_div_assoc, h1, Nat.factorial_succ]
    push_cast
    have hj : ((j : ℚ) + 1) ≠ 0 := by positivity
    field_simp [hj]
  rw [hstep]
  simp only [q13, sum_div]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  have hiN : i ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hi)
  have hsub : N - i ≤ N := by omega
  rw [q11 (N - i) N hsub, mul_sum]
  refine sum_congr rfl fun j _ => by ring

lemma q18 (N : ℕ) :
    q30 (N + 1) =
      ∑ k ∈ range (N + 1),
        (if Odd k then -((N.choose k : ℚ) * q30 (N - k)) else 0) := by
  have h := congr_arg (fun x => (N.factorial : ℚ) * coeff N x) q14
  have hlhs : (N.factorial : ℚ) * coeff N (q29 q27) = q30 (N + 1) := by
    rw [q12]
    simp only [q30, q27, coeff_mk, Nat.factorial_succ]
    push_cast
    ring
  rw [hlhs] at h
  rw [h, q13, mul_sum]
  refine sum_congr rfl fun k hk => ?_
  have hkN : k ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hk)
  rw [q12]
  simp only [g, coeff_mk]
  by_cases hodd : Odd k
  · have heven : Even (k + 1) := by
      rcases hodd with ⟨m, rfl⟩
      exact ⟨m + 1, by omega⟩
    rw [if_pos ⟨heven, Nat.succ_ne_zero k⟩, if_pos hodd]
    have hfac : (N.choose k : ℚ) * (k.factorial : ℚ) * ((N - k).factorial : ℚ) = (N.factorial : ℚ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkN
    have hkfac : ((k + 1).factorial : ℚ) = ((k + 1 : ℕ) : ℚ) * (k.factorial : ℚ) := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    have hk1ne : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    have hkfne : (k.factorial : ℚ) ≠ 0 := by positivity
    have hnkne : ((N - k).factorial : ℚ) ≠ 0 := by positivity
    simp only [q30, q27, coeff_mk]
    rw [hkfac, ← hfac]
    field_simp [hk1ne, hkfne, hnkne]
  · have hneven : ¬ Even (k + 1) := by
      intro hev
      apply hodd
      rcases hev with ⟨m, hm⟩
      cases m with
      | zero => omega
      | succ m => exact ⟨m, by omega⟩
    rw [if_neg (fun h => hneven h.1), if_neg hodd]
    ring

lemma q17 : ∀ N : ℕ, ∃ z : ℤ, q30 N = (z : ℚ) := by
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    cases N with
    | zero =>
      refine ⟨1, ?_⟩
      simp [q30]
    | succ N =>
      rw [q18]
      have hterm : ∀ k ∈ range (N + 1),
          ∃ z : ℤ, (if Odd k then -((N.choose k : ℚ) * q30 (N - k)) else 0) = (z : ℚ) := by
        intro k hk
        have hkN : N - k < N + 1 := by omega
        rcases ih (N - k) hkN with ⟨z, hz⟩
        by_cases hodd : Odd k
        · refine ⟨-((N.choose k : ℤ) * z), ?_⟩
          rw [if_pos hodd, hz]
          push_cast
          ring
        · refine ⟨0, ?_⟩
          rw [if_neg hodd]
          simp
      choose f hf using hterm
      refine ⟨∑ k ∈ attach (range (N + 1)), f k.1 k.2, ?_⟩
      rw [Int.cast_sum]
      rw [← sum_attach (range (N + 1))]
      refine sum_congr rfl fun k _ => hf k.1 k.2

lemma q20 (n : ℕ) : ((a n : ℤ) : ℝ) = (q30 (2 * n) : ℝ) := by
  rcases q17 (2 * n) with ⟨z, hz⟩
  have ha : a n = z := by
    change (q30 (2 * n)).num = z
    rw [hz, Rat.num_intCast]
  rw [ha, hz]
  norm_cast

-- Step 2: Exponential power series and cosh expansion

noncomputable def q28 (c : ℚ) : PowerSeries ℚ :=
  mk fun k => c ^ k / (k.factorial : ℚ)

lemma expQ_zero : q28 0 = 1 := by
  ext k
  cases k with
  | zero => simp [q28]
  | succ k => simp [q28, coeff_one]

lemma expQ_mul (x y : ℚ) : q28 x * q28 y = q28 (x + y) := by
  ext k
  simp only [q13, q28, coeff_mk]
  rw [add_pow]
  have hkfac : (k.factorial : ℚ) ≠ 0 := by positivity
  rw [sum_div]
  refine sum_congr rfl fun m hm => ?_
  have hmk : m ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hm)
  have hchoose : (k.choose m : ℚ) * (m.factorial : ℚ) * ((k - m).factorial : ℚ) = (k.factorial : ℚ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hmk
  have hmne : (m.factorial : ℚ) ≠ 0 := by positivity
  have hkmne : ((k - m).factorial : ℚ) ≠ 0 := by positivity
  have hchoosene : (k.choose m : ℚ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hmk).ne'
  rw [← hchoose]
  field_simp [hmne, hkmne, hchoosene]

lemma expQ_pow (c : ℚ) : ∀ r : ℕ, q28 c ^ r = q28 ((r : ℚ) * c)
  | 0 => by simp [expQ_zero]
  | r + 1 => by
      rw [pow_succ, expQ_pow c r, expQ_mul]
      congr 1
      push_cast
      ring

noncomputable def q26 : PowerSeries ℚ :=
  (1 / 2 : ℚ) • (q28 1 + q28 (-1))

lemma g_eq_one_sub_cSeries : g = 1 - q26 := by
  ext k
  simp only [g, q26, map_sub, map_smul, map_add, smul_eq_mul, q28,
    coeff_mk, coeff_one, one_pow]
  by_cases hk0 : k = 0
  · subst hk0
    simp
    norm_num
  · by_cases hev : Even k
    · rw [if_pos ⟨hev, hk0⟩, if_neg hk0, hev.neg_one_pow]
      ring
    · have hodd : Odd k := Nat.not_even_iff_odd.mp hev
      rw [if_neg (fun h => hev h.1), if_neg hk0, hodd.neg_one_pow]
      ring

noncomputable def q31 (r N : ℕ) : ℝ :=
  (1 / 2 : ℝ) ^ r *
    ∑ m ∈ range (r + 1),
      (r.choose m : ℝ) * (2 * (m : ℝ) - (r : ℝ)) ^ N

lemma q2 (r N : ℕ) :
    ((N.factorial : ℚ) * coeff N (q26 ^ r) : ℝ) = q31 r N := by
  have hc : q26 ^ r =
      ((1 / 2 : ℚ) ^ r) • ∑ m ∈ range (r + 1),
        (r.choose m : ℚ) • q28 (2 * (m : ℚ) - (r : ℚ)) := by
    rw [q26, smul_pow, add_pow]
    congr 1
    refine sum_congr rfl fun m hm => ?_
    have hmr : m ≤ r := Nat.lt_succ_iff.mp (mem_range.mp hm)
    rw [expQ_pow, expQ_pow, expQ_mul]
    have hcast : (m : ℚ) * 1 + ((r - m : ℕ) : ℚ) * (-1) = 2 * (m : ℚ) - (r : ℚ) := by
      have hsub : ((r - m : ℕ) : ℚ) = (r : ℚ) - (m : ℚ) := Nat.cast_sub hmr
      rw [hsub]
      ring
    rw [hcast, ← nsmul_eq_mul', ← Nat.cast_smul_eq_nsmul ℚ]
  rw [hc, map_smul, map_sum, smul_eq_mul]
  have hQ :
      (N.factorial : ℚ) * ((1 / 2 : ℚ) ^ r *
        ∑ m ∈ range (r + 1),
          coeff N ((r.choose m : ℚ) • q28 (2 * (m : ℚ) - (r : ℚ)))) =
      (1 / 2 : ℚ) ^ r * ∑ m ∈ range (r + 1),
        (r.choose m : ℚ) * (2 * (m : ℚ) - (r : ℚ)) ^ N := by
    rw [← mul_assoc, mul_comm (N.factorial : ℚ), mul_assoc, mul_sum]
    congr 1
    refine sum_congr rfl fun m _ => ?_
    simp only [map_smul, smul_eq_mul, q28, coeff_mk]
    have hN : (N.factorial : ℚ) ≠ 0 := by positivity
    field_simp [hN]
  rw [← Rat.cast_mul, hQ]
  simp only [q31, Rat.cast_mul, Rat.cast_pow, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat,
    Rat.cast_sum, Rat.cast_natCast, Rat.cast_sub]

lemma q3 (j N : ℕ) :
    ((N.factorial : ℝ) * ((coeff N (g ^ j) : ℚ) : ℝ)) =
      ∑ r ∈ range (j + 1), (-1 : ℝ) ^ r * (j.choose r : ℝ) * q31 r N := by
  have hg : g ^ j = ∑ r ∈ range (j + 1),
      ((-1 : ℚ) ^ r * (j.choose r : ℚ)) • q26 ^ r := by
    rw [g_eq_one_sub_cSeries, sub_eq_add_neg, add_comm, add_pow]
    refine sum_congr rfl fun r _ => ?_
    rw [one_pow, mul_one, ← neg_one_smul ℚ q26, smul_pow, ← nsmul_eq_mul',
      ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, mul_comm]
  rw [hg, map_sum]
  push_cast
  rw [mul_sum]
  refine sum_congr rfl fun r _ => ?_
  rw [map_smul, smul_eq_mul]
  push_cast
  have hcr := q2 r N
  push_cast at hcr
  calc
    (N.factorial : ℝ) * ((-1 : ℝ) ^ r * (j.choose r : ℝ) * ((coeff N (q26 ^ r) : ℚ) : ℝ))
      = (-1 : ℝ) ^ r * (j.choose r : ℝ) * ((N.factorial : ℝ) * ((coeff N (q26 ^ r) : ℚ) : ℝ)) := by
        ring
    _ = (-1 : ℝ) ^ r * (j.choose r : ℝ) * q31 r N := by rw [hcr]

-- Step 3: Summability and Dobinski rearrangement

lemma q32 (r N : ℕ) : |q31 r N| ≤ (r : ℝ) ^ N := by
  unfold q31
  rw [abs_mul, abs_pow, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
  have hsum :
      |∑ m ∈ range (r + 1), (r.choose m : ℝ) * (2 * (m : ℝ) - (r : ℝ)) ^ N| ≤
        ∑ m ∈ range (r + 1), (r.choose m : ℝ) * (r : ℝ) ^ N := by
    refine le_trans (abs_sum_le_sum_abs _ _) ?_
    refine sum_le_sum fun m hm => ?_
    have hmr : m ≤ r := Nat.lt_succ_iff.mp (mem_range.mp hm)
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_pow]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ N
    rw [abs_le]
    have hmle : (m : ℝ) ≤ (r : ℝ) := by exact_mod_cast hmr
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg _
    constructor <;> linarith
  calc
    (1 / 2 : ℝ) ^ r * |∑ m ∈ range (r + 1), (r.choose m : ℝ) * (2 * (m : ℝ) - (r : ℝ)) ^ N|
      ≤ (1 / 2 : ℝ) ^ r * ∑ m ∈ range (r + 1), (r.choose m : ℝ) * (r : ℝ) ^ N := by
        exact mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (1 / 2 : ℝ) ^ r * ((∑ m ∈ range (r + 1), (r.choose m : ℝ)) * (r : ℝ) ^ N) := by
        rw [sum_mul]
    _ = (1 / 2 : ℝ) ^ r * ((2 : ℝ) ^ r * (r : ℝ) ^ N) := by
        have hbin : ∑ m ∈ range (r + 1), (r.choose m : ℝ) = (2 : ℝ) ^ r := by
          exact_mod_cast Nat.sum_range_choose r
        rw [hbin]
    _ = (r : ℝ) ^ N := by
        rw [← mul_assoc, ← mul_pow]
        norm_num

lemma q4 (N : ℕ) :
    Summable (fun r : ℕ => (r : ℝ) ^ N / (r.factorial : ℝ)) := by
  refine Summable.of_nonneg_of_le (fun r => by positivity) (fun r => ?_)
    (Real.summable_pow_div_factorial ((2 : ℝ) ^ N))
  gcongr
  rw [← pow_mul, mul_comm N r, pow_mul]
  refine pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ N
  exact_mod_cast Nat.le_of_lt (Nat.lt_two_pow_self (n := r))

lemma q33 :
    Summable (fun s : ℕ => (1 : ℝ) / (s.factorial : ℝ)) := by
  simpa using Real.summable_pow_div_factorial (1 : ℝ)

lemma q34 :
    (∑' s : ℕ, (1 : ℝ) / (s.factorial : ℝ)) = Real.exp 1 := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  simp

def q25 : (Σ j : ℕ, Fin (j + 1)) ≃ ℕ × ℕ where
  toFun x := (x.1 - x.2.1, x.2.1)
  invFun p := ⟨p.1 + p.2, ⟨p.2, by omega⟩⟩
  left_inv x := by
    rcases x with ⟨j, ⟨r, hr⟩⟩
    dsimp
    have h : j - r + r = j := by omega
    refine Sigma.ext h ?_
    exact (Fin.heq_ext_iff (by simp [h])).mpr rfl
  right_inv p := by
    rcases p with ⟨s, r⟩
    ext <;> simp

lemma q19 (n : ℕ) :
    (q30 (2 * n) : ℝ) =
      Real.exp 1 * ∑' r : ℕ, ((-1 : ℝ) ^ r / (r.factorial : ℝ)) * q31 r (2 * n) := by
  let f : ℕ → ℝ := fun s => (1 : ℝ) / (s.factorial : ℝ)
  let h : ℕ → ℝ := fun r => ((-1 : ℝ) ^ r / (r.factorial : ℝ)) * q31 r (2 * n)
  have hf_norm : Summable (fun s => ‖f s‖) := by
    simpa [f, Real.norm_eq_abs, abs_of_nonneg (by positivity : ∀ s : ℕ, (0 : ℝ) ≤ 1 / s.factorial)]
      using q33
  have hh_norm : Summable (fun r => ‖h r‖) := by
    refine Summable.of_nonneg_of_le (fun r => norm_nonneg _) (fun r => ?_)
      (q4 (2 * n))
    simp only [h, Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) r.factorial)]
    rw [one_div, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (q32 r (2 * n)) (Nat.cast_nonneg _)
  have hprod_norm : Summable (fun p : ℕ × ℕ => ‖f p.1 * h p.2‖) := by
    simpa [norm_mul] using hf_norm.mul_of_nonneg hh_norm (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  have hprod : Summable (fun p : ℕ × ℕ => f p.1 * h p.2) := hprod_norm.of_norm
  have hmul : Real.exp 1 * (∑' r : ℕ, h r) = ∑' p : ℕ × ℕ, f p.1 * h p.2 := by
    rw [← q34]
    exact tsum_mul_tsum_of_summable_norm hf_norm hh_norm
  rw [hmul]
  rw [← q25.tsum_eq (fun p : ℕ × ℕ => f p.1 * h p.2)]
  have hsigma : Summable (fun x : Σ j : ℕ, Fin (j + 1) => f (q25 x).1 * h (q25 x).2) :=
    (q25.summable_iff).mpr hprod
  rw [hsigma.tsum_sigma' (fun _ => Summable.of_finite)]
  have hinner : ∀ j : ℕ,
      (∑' r : Fin (j + 1), f (j - r.1) * h r.1) =
        ((2 * n).factorial : ℝ) * ((coeff (2 * n) (g ^ j) : ℚ) : ℝ) / (j.factorial : ℝ) := by
    intro j
    rw [tsum_fintype, Fin.sum_univ_eq_sum_range (fun r => f (j - r) * h r)]
    rw [q3 j (2 * n), sum_div]
    refine sum_congr rfl fun r hr => ?_
    have hrj : r ≤ j := Nat.lt_succ_iff.mp (mem_range.mp hr)
    have hchoose : (j.choose r : ℝ) * (r.factorial : ℝ) * ((j - r).factorial : ℝ) = (j.factorial : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hrj
    have hrne : (r.factorial : ℝ) ≠ 0 := by positivity
    have hjrne : ((j - r).factorial : ℝ) ≠ 0 := by positivity
    have hjne : (j.factorial : ℝ) ≠ 0 := by positivity
    have hchoosene : (j.choose r : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hrj).ne'
    simp only [f, h]
    rw [← hchoose]
    field_simp [hrne, hjrne, hjne, hchoosene]
  have heq : (∑' j : ℕ, ∑' r : Fin (j + 1), f (q25 ⟨j, r⟩).1 * h (q25 ⟨j, r⟩).2) =
      ∑' j : ℕ, ((2 * n).factorial : ℝ) * ((coeff (2 * n) (g ^ j) : ℚ) : ℝ) / (j.factorial : ℝ) := by
    refine tsum_congr fun j => ?_
    simpa [q25] using hinner j
  rw [heq]
  rw [tsum_eq_sum (s := range (2 * n + 1))]
  · simp only [q30, Rat.cast_mul, Rat.cast_natCast, Rat.cast_sum, Rat.cast_div]
    rw [mul_sum]
    refine sum_congr rfl fun j _ => by ring
  · intro j hj
    have hlt : 2 * n < j := by
      simp only [mem_range] at hj
      omega
    rw [q1 j (2 * n) hlt]
    simp

-- Step 4: Reindex (r, m) into ℕ × ℕ and split into diagonal + upper + lower

def q24 : (ℕ ⊕ (ℕ × ℕ) ⊕ (ℕ × ℕ)) ≃ ℕ × ℕ where
  toFun
    | Sum.inl m => (m, m)
    | Sum.inr (Sum.inl p) => (p.2, p.2 + p.1 + 1)
    | Sum.inr (Sum.inr p) => (p.2 + p.1 + 1, p.2)
  invFun p :=
    if p.1 = p.2 then Sum.inl p.1
    else if p.1 < p.2 then Sum.inr (Sum.inl (p.2 - p.1 - 1, p.1))
    else Sum.inr (Sum.inr (p.1 - p.2 - 1, p.2))
  left_inv x := by
    rcases x with m | (⟨k, m⟩ | ⟨k, m⟩)
    · simp
    · have h1 : m ≠ m + k + 1 := by omega
      have h2 : m < m + k + 1 := by omega
      have h3 : m + k + 1 - m - 1 = k := by omega
      simp [h1, h2, h3]
    · have h1 : m + k + 1 ≠ m := by omega
      have h2 : ¬ (m + k + 1 < m) := by omega
      have h3 : m + k + 1 - m - 1 = k := by omega
      simp [h1, h2, h3]
  right_inv p := by
    rcases p with ⟨a, b⟩
    by_cases h1 : a = b
    · subst h1; simp
    · by_cases h2 : a < b
      · simp [h1, h2]
        omega
      · simp [h1, h2]
        omega

lemma q36 {α β : Type*} (f : α ⊕ β → ℝ)
    (h1 : Summable (fun a => f (Sum.inl a))) (h2 : Summable (fun b => f (Sum.inr b))) :
    (∑' x : α ⊕ β, f x) = (∑' a : α, f (Sum.inl a)) + (∑' b : β, f (Sum.inr b)) := by
  let f1 : α ⊕ β → ℝ := Sum.elim (fun a => f (Sum.inl a)) (fun _ => 0)
  let f2 : α ⊕ β → ℝ := Sum.elim (fun _ => 0) (fun b => f (Sum.inr b))
  have hf1 : HasSum f1 (∑' a : α, f (Sum.inl a)) := by
    rw [← Function.Injective.hasSum_iff Sum.inl_injective]
    · exact h1.hasSum
    · rintro (a | b) h
      · exact absurd ⟨a, rfl⟩ h
      · rfl
  have hf2 : HasSum f2 (∑' b : β, f (Sum.inr b)) := by
    rw [← Function.Injective.hasSum_iff Sum.inr_injective]
    · exact h2.hasSum
    · rintro (a | b) h
      · rfl
      · exact absurd ⟨b, rfl⟩ h
  have hadd : HasSum f ((∑' a : α, f (Sum.inl a)) + (∑' b : β, f (Sum.inr b))) := by
    have hsum := hf1.add hf2
    have heq : (fun x => f1 x + f2 x) = f := by
      funext x
      cases x <;> simp [f1, f2]
    rwa [heq] at hsum
  exact hadd.tsum_eq

noncomputable def q23 (n : ℕ) (p : ℕ × ℕ) : ℝ :=
  ((-1 : ℝ) / 2) ^ (p.1 + p.2) / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ)) *
    ((p.2 : ℝ) - (p.1 : ℝ)) ^ (2 * n)

lemma q21 (n : ℕ) : Summable (q23 n) := by
  have hG_norm : Summable (fun p : ℕ × ℕ => ‖q23 n p‖) := by
    let u : ℕ → ℝ := fun a => ((2 : ℝ) ^ (2 * n)) ^ a / (a.factorial : ℝ)
    have hu : Summable u := Real.summable_pow_div_factorial ((2 : ℝ) ^ (2 * n))
    have hu_prod : Summable (fun p : ℕ × ℕ => u p.1 * u p.2) :=
      hu.mul_of_nonneg hu (fun _ => by positivity) (fun _ => by positivity)
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => ?_) hu_prod
    simp only [q23, u, Real.norm_eq_abs, abs_mul, abs_div, abs_pow,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (p.1.factorial : ℝ) * (p.2.factorial : ℝ))]
    have hhalf : (|(-1 : ℝ)| / |(2 : ℝ)|) ^ (p.1 + p.2) ≤ 1 := by
      have : |(-1 : ℝ)| / |(2 : ℝ)| = 1 / 2 := by norm_num
      rw [this]
      exact pow_le_one₀ (by positivity) (by norm_num)
    have hdiff : |(p.2 : ℝ) - (p.1 : ℝ)| ≤ (2 : ℝ) ^ (p.1 + p.2) := by
      have h1 : |(p.2 : ℝ) - (p.1 : ℝ)| ≤ (p.1 : ℝ) + (p.2 : ℝ) := by
        rw [abs_le]
        constructor <;> linarith [Nat.cast_nonneg (α := ℝ) p.1, Nat.cast_nonneg (α := ℝ) p.2]
      have h2 : (p.1 : ℝ) + (p.2 : ℝ) ≤ (2 : ℝ) ^ (p.1 + p.2) := by
        exact_mod_cast Nat.le_of_lt (Nat.lt_two_pow_self (n := p.1 + p.2))
      exact le_trans h1 h2
    have hpow : |(p.2 : ℝ) - (p.1 : ℝ)| ^ (2 * n) ≤
        ((2 : ℝ) ^ (2 * n)) ^ p.1 * ((2 : ℝ) ^ (2 * n)) ^ p.2 := by
      calc
        |(p.2 : ℝ) - (p.1 : ℝ)| ^ (2 * n)
          ≤ ((2 : ℝ) ^ (p.1 + p.2)) ^ (2 * n) := pow_le_pow_left₀ (abs_nonneg _) hdiff (2 * n)
        _ = ((2 : ℝ) ^ (2 * n)) ^ (p.1 + p.2) := by rw [← pow_mul, mul_comm, pow_mul]
        _ = ((2 : ℝ) ^ (2 * n)) ^ p.1 * ((2 : ℝ) ^ (2 * n)) ^ p.2 := by rw [pow_add]
    calc
      (|(-1 : ℝ)| / |(2 : ℝ)|) ^ (p.1 + p.2) / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ)) *
          |(p.2 : ℝ) - (p.1 : ℝ)| ^ (2 * n)
        ≤ 1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ)) *
            (((2 : ℝ) ^ (2 * n)) ^ p.1 * ((2 : ℝ) ^ (2 * n)) ^ p.2) := by
          refine mul_le_mul ?_ hpow (pow_nonneg (abs_nonneg _) _) (by positivity)
          exact div_le_div_of_nonneg_right hhalf (by positivity)
      _ = ((2 : ℝ) ^ (2 * n)) ^ p.1 / (p.1.factorial : ℝ) *
            (((2 : ℝ) ^ (2 * n)) ^ p.2 / (p.2.factorial : ℝ)) := by ring
  exact hG_norm.of_norm

lemma q5 (n : ℕ) :
    (∑' r : ℕ, ((-1 : ℝ) ^ r / (r.factorial : ℝ)) * q31 r (2 * n)) =
      ∑' p : ℕ × ℕ, q23 n p := by
  have hG : Summable (q23 n) := q21 n
  rw [← q25.tsum_eq (q23 n)]
  have hsigma : Summable (fun x : Σ r : ℕ, Fin (r + 1) => q23 n (q25 x)) :=
    (q25.summable_iff).mpr hG
  rw [hsigma.tsum_sigma' (fun _ => Summable.of_finite)]
  refine tsum_congr fun r => ?_
  rw [tsum_fintype]
  dsimp only [q25, Equiv.coe_fn_mk]
  rw [Fin.sum_univ_eq_sum_range (fun m => q23 n (r - m, m))]
  simp only [q31]
  rw [← mul_assoc, mul_sum]
  refine sum_congr rfl fun m hm => ?_
  have hmr : m ≤ r := Nat.lt_succ_iff.mp (mem_range.mp hm)
  have hadd : r - m + m = r := Nat.sub_add_cancel hmr
  have hchoose : (r.choose m : ℝ) * (m.factorial : ℝ) * ((r - m).factorial : ℝ) = (r.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hmr
  have hsub : (m : ℝ) - ((r - m : ℕ) : ℝ) = 2 * (m : ℝ) - (r : ℝ) := by
    rw [Nat.cast_sub hmr]
    ring
  have hmne : (m.factorial : ℝ) ≠ 0 := by positivity
  have hrmne : ((r - m).factorial : ℝ) ≠ 0 := by positivity
  have hrne : (r.factorial : ℝ) ≠ 0 := by positivity
  have hchoosene : (r.choose m : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hmr).ne'
  simp only [q23, hadd, hsub]
  rw [← hchoose, div_pow, div_pow]
  field_simp [hmne, hrmne, hrne, hchoosene]
  rw [one_pow, one_mul]

lemma q6 (n : ℕ) (hn : 0 < n) :
    (∑' p : ℕ × ℕ, q23 n p) =
      2 * ∑' p : ℕ × ℕ, q23 n (p.2, p.2 + p.1 + 1) := by
  have hG : Summable (q23 n) := q21 n
  rw [← q24.tsum_eq (q23 n)]
  have hsplit : Summable (fun x => q23 n (q24 x)) := (q24.summable_iff).mpr hG
  have hdiag_sum : Summable (fun m : ℕ => q23 n (q24 (Sum.inl m))) :=
    hsplit.comp_injective Sum.inl_injective
  have hrest_sum : Summable (fun y : (ℕ × ℕ) ⊕ (ℕ × ℕ) => q23 n (q24 (Sum.inr y))) :=
    hsplit.comp_injective Sum.inr_injective
  have hup_sum : Summable (fun p : ℕ × ℕ => q23 n (q24 (Sum.inr (Sum.inl p)))) :=
    hrest_sum.comp_injective Sum.inl_injective
  have hlo_sum : Summable (fun p : ℕ × ℕ => q23 n (q24 (Sum.inr (Sum.inr p)))) :=
    hrest_sum.comp_injective Sum.inr_injective
  rw [q36 (fun x => q23 n (q24 x)) hdiag_sum hrest_sum,
    q36 (fun y => q23 n (q24 (Sum.inr y))) hup_sum hlo_sum]
  have hdiag : (∑' m : ℕ, q23 n (q24 (Sum.inl m))) = 0 := by
    rw [tsum_congr fun m => ?_, tsum_zero]
    simp only [q24, Equiv.coe_fn_mk, q23, sub_self, zero_pow (by omega : 2 * n ≠ 0), mul_zero]
  have hsymm : ∀ p : ℕ × ℕ,
      q23 n (q24 (Sum.inr (Sum.inr p))) = q23 n (q24 (Sum.inr (Sum.inl p))) := by
    intro ⟨k, m⟩
    simp only [q24, Equiv.coe_fn_mk, q23]
    have hadd : m + k + 1 + m = m + (m + k + 1) := by omega
    have hmul : ((m + k + 1).factorial : ℝ) * (m.factorial : ℝ) =
        (m.factorial : ℝ) * ((m + k + 1).factorial : ℝ) := mul_comm _ _
    have hneg : ((m : ℝ) - ((m + k + 1 : ℕ) : ℝ)) ^ (2 * n) =
        (((m + k + 1 : ℕ) : ℝ) - (m : ℝ)) ^ (2 * n) := by
      have : (m : ℝ) - ((m + k + 1 : ℕ) : ℝ) = -(((m + k + 1 : ℕ) : ℝ) - (m : ℝ)) := by ring
      rw [this, Even.neg_pow (even_two_mul n)]
    rw [hadd, hmul, hneg]
  rw [hdiag, zero_add, tsum_congr hsymm, ← two_mul]
  rfl

lemma q22 (n k m : ℕ) :
    q23 n (m, m + k + 1) =
      (((k : ℝ) + 1) ^ (2 * n)) *
        (((-1 : ℝ) / 2) ^ (2 * m + (k + 1)) / ((m.factorial : ℝ) * ((m + (k + 1)).factorial : ℝ))) := by
  simp only [q23]
  have h1 : m + (m + k + 1) = 2 * m + (k + 1) := by omega
  have h2 : ((m + k + 1 : ℕ) : ℝ) - (m : ℝ) = (k : ℝ) + 1 := by push_cast; ring
  have h3 : m + k + 1 = m + (k + 1) := by omega
  rw [h1, h2, h3]
  ring

lemma q37 (f : ℕ × ℕ → ℝ) (hf : Summable f)
    (hfk : ∀ k : ℕ, Summable (fun m : ℕ => f (k, m))) :
    (∑' p : ℕ × ℕ, f p) = ∑' k : ℕ, ∑' m : ℕ, f (k, m) :=
  hf.tsum_prod' hfk

lemma q7 (n : ℕ) :
    (∑' p : ℕ × ℕ, q23 n (p.2, p.2 + p.1 + 1)) =
      ∑' k : ℕ, ∑' m : ℕ, q23 n (m, m + k + 1) := by
  have hup_inj : Function.Injective (fun p : ℕ × ℕ => (p.2, p.2 + p.1 + 1)) := by
    intro ⟨k₁, m₁⟩ ⟨k₂, m₂⟩ h
    simp only [Prod.mk.injEq] at h
    ext <;> omega
  have hup_sum : Summable (fun p : ℕ × ℕ => q23 n (p.2, p.2 + p.1 + 1)) :=
    (q21 n).comp_injective hup_inj
  have hup_k : ∀ k : ℕ, Summable (fun m : ℕ => q23 n ((k, m).2, (k, m).2 + (k, m).1 + 1)) :=
    fun k =>
      hup_sum.comp_injective
        (show Function.Injective (fun m : ℕ => (k, m)) from fun _ _ h => (Prod.mk.inj h).2)
  rw [q37 (fun p => q23 n (p.2, p.2 + p.1 + 1)) hup_sum hup_k]

lemma q8 (n k : ℕ) :
    (∑' m : ℕ, q23 n (m, m + k + 1)) =
      (((k : ℝ) + 1) ^ (2 * n)) * besselIneg1 (k + 1) := by
  have hup_k : Summable (fun m : ℕ => q23 n (m, m + k + 1)) :=
    (q21 n).comp_injective
      (show Function.Injective (fun m : ℕ => (m, m + k + 1)) from fun _ _ h => (Prod.mk.inj h).1)
  have hc_ne : (((k : ℝ) + 1) ^ (2 * n)) ≠ 0 := by positivity
  have hbes_sum : Summable (fun m : ℕ =>
      ((-1 : ℝ) / 2) ^ (2 * m + (k + 1)) / ((m.factorial : ℝ) * ((m + (k + 1)).factorial : ℝ))) := by
    have hmul := hup_k.mul_left ((((k : ℝ) + 1) ^ (2 * n))⁻¹)
    refine hmul.congr fun m => ?_
    rw [q22, inv_mul_cancel_left₀ hc_ne]
  have hhas := hbes_sum.hasSum.mul_left (((k : ℝ) + 1) ^ (2 * n))
  rw [besselIneg1, ← hhas.tsum_eq]
  exact tsum_congr fun m => q22 n k m

lemma q9 (n : ℕ) :
    (∑' p : ℕ × ℕ, q23 n (p.2, p.2 + p.1 + 1)) =
      ∑' k : ℕ, (((k : ℝ) + 1) ^ (2 * n)) * besselIneg1 (k + 1) := by
  rw [q7 n]
  exact tsum_congr fun k => q8 n k

lemma q10 (n : ℕ) (hn : 0 < n) :
    (∑' r : ℕ, ((-1 : ℝ) ^ r / (r.factorial : ℝ)) * q31 r (2 * n)) =
      2 * ∑' k : ℕ, (((k : ℝ) + 1) ^ (2 * n)) * besselIneg1 (k + 1) := by
  rw [q5 n, q6 n hn, q9 n]

end Lane2A260884P

theorem Lane2A260884P.parent_thm : ∀ n : ℕ, 0 < n →
    ((OMA.S_oeis_a260884_c2.a n : ℤ) : ℝ) =
      2 * Real.exp 1 * ∑' k : ℕ, (((k : ℝ) + 1) ^ (2 * n)) * OMA.S_oeis_a260884_c2.besselIneg1 (k + 1) := by
  intro n hn
  rw [Lane2A260884P.q20 n,
    Lane2A260884P.q19 n,
    Lane2A260884P.q10 n hn]
  ring

/-! ### The count (new): the series side -/

namespace Lane2A260884

open OMA.S_oeis_a260884_c2 PowerSeries Finset

noncomputable section

theorem g_zero : constantCoeff g = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply]; simp [g]

theorem g_has : HasSubst g := HasSubst.of_constantCoeff_zero' g_zero

/-- The e.g.f. exp(g). -/
def E : PowerSeries ℚ := (exp ℚ).subst g

def jet (f : PowerSeries ℚ) (n : ℕ) : ℚ := n.factorial * coeff n f

theorem jet_deriv (f : PowerSeries ℚ) (n : ℕ) : jet (derivative ℚ f) n = jet f (n + 1) := by
  rw [jet, jet, coeff_derivative, Nat.factorial_succ]; push_cast; ring

theorem jet_mul (f h : PowerSeries ℚ) (n : ℕ) :
    jet (f * h) n = ∑ i ∈ range (n + 1), (n.choose i : ℚ) * jet f i * jet h (n - i) := by
  rw [jet, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have h0 : (n.choose i : ℚ) * (i.factorial : ℚ) * (n - i).factorial = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (Finset.mem_range_succ_iff.mp hi)
  unfold jet
  linear_combination (coeff i f * coeff (n - i) h) * -h0

theorem E_deriv : derivative ℚ E = derivative ℚ g * E := by
  rw [E, derivative_subst g_has, derivative_exp, mul_comm]

theorem coeff_E (m : ℕ) :
    coeff m E = ∑ j ∈ range (m + 1), (coeff m (g ^ j)) / (j.factorial : ℚ) := by
  have sf : Function.support (fun j : ℕ => coeff j (exp ℚ) • coeff m (g ^ j))
      ⊆ (range (m + 1) : Finset ℕ) := by
    intro j hj
    rw [Function.mem_support] at hj
    simp only [Finset.coe_range, Set.mem_Iio]
    by_contra! h
    have ord := le_order_pow_of_constantCoeff_eq_zero j g_zero
    have nlt : (m : ℕ∞) < (j : ℕ∞) := by exact_mod_cast (show m < j by omega)
    have e := coeff_of_lt_order (R := ℚ) m (lt_of_lt_of_le nlt ord)
    simp [e] at hj
  rw [E, coeff_subst' g_has, finsum_eq_sum_of_support_subset _ sf]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [coeff_exp, smul_eq_mul]
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
  ring

theorem jet_g_succ (i : ℕ) : jet (derivative ℚ g) i = if Odd i then -1 else 0 := by
  rw [jet_deriv, jet]
  simp only [g, coeff_mk]
  by_cases h : Odd i
  · have he : Even (i + 1) := h.add_one
    rw [if_pos ⟨he, by omega⟩, if_pos h]
    field_simp
  · have he : ¬ Even (i + 1) := by rw [Nat.even_add_one]; simpa using h
    rw [if_neg (fun hh => he hh.1), if_neg h, mul_zero]

theorem jet_E_zero : jet E 0 = 1 := by
  rw [jet, coeff_E]; simp

theorem jet_E_succ (m : ℕ) :
    jet E (m + 1) = ∑ i ∈ range (m + 1), (m.choose i : ℚ) * (if Odd i then -jet E (m - i) else 0) := by
  rw [← jet_deriv, E_deriv, jet_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [jet_g_succ]
  split_ifs <;> ring

theorem a_eq_jet (n : ℕ) : a n = (jet E (2 * n)).num := by
  rw [jet, coeff_E]; rfl

end

end Lane2A260884

/-! ### The count (new): signed even-block partitions by the block of one point -/

namespace Lane2A260884C

open Classical Finset

instance setoid_finite (α : Type) [Finite α] : Finite (Setoid α) :=
  Finite.of_injective (fun r : Setoid α => r.r) (fun r s h => Setoid.ext (fun x y => by
    change r.r x y ↔ s.r x y
    rw [show r.r = s.r from h]))

noncomputable instance setoid_fintype (α : Type) [Finite α] : Fintype (Setoid α) :=
  Fintype.ofFinite _

def EB {α : Type} (r : Setoid α) : Prop := ∀ x : α, Even (Nat.card {y : α // r x y})

noncomputable def W (α : Type) [Fintype α] : ℤ :=
  ∑ r ∈ (univ : Finset (Setoid α)).filter EB, (-1 : ℤ) ^ Nat.card (Quotient r)

theorem card_quot_ker {α β : Type} [Finite β] (f : α → β) (hf : Function.Surjective f) :
    Nat.card (Quotient (Setoid.ker f)) = Nat.card β := by
  rw [Nat.card_congr (Setoid.quotientKerEquivOfSurjective f hf)]

section
variable {α : Type} [Fintype α] (a : α)

abbrev Y := {x : α // x ≠ a}

variable (D : Finset (Y a))

abbrev Z := {y : Y a // y ∉ D}

noncomputable def kap (r : Setoid (Z a D)) (x : α) : Option (Quotient r) :=
  if h : x = a then none else
    if h2 : (⟨x, h⟩ : Y a) ∈ D then none else some (Quotient.mk r ⟨⟨x, h⟩, h2⟩)

noncomputable def ext (r : Setoid (Z a D)) : Setoid α := Setoid.ker (kap a D r)

def res (R : Setoid α) : Setoid (Z a D) := R.comap (fun z => z.1.1)

noncomputable def cl (R : Setoid α) : Finset (Y a) := univ.filter (fun y => R a y.1)

theorem kap_z (r : Setoid (Z a D)) (z : Z a D) : kap a D r z.1.1 = some (Quotient.mk r z) := by
  simp [kap, z.1.2, z.2]

theorem kap_none (r : Setoid (Z a D)) (x : α) :
    kap a D r x = none ↔ (x = a ∨ ∃ h : x ≠ a, (⟨x, h⟩ : Y a) ∈ D) := by
  unfold kap
  by_cases h : x = a
  · simp [h]
  · by_cases h2 : (⟨x, h⟩ : Y a) ∈ D <;> simp [h, h2]

theorem ext_rel (r : Setoid (Z a D)) (x y : α) : ext a D r x y ↔ kap a D r x = kap a D r y :=
  Iff.rfl

theorem res_ext (r : Setoid (Z a D)) : res a D (ext a D r) = r := by
  ext z w
  change ext a D r z.1.1 w.1.1 ↔ r z w
  rw [ext_rel, kap_z, kap_z, Option.some.injEq, Quotient.eq]

theorem cl_ext (r : Setoid (Z a D)) : cl a (ext a D r) = D := by
  ext y
  simp only [cl, mem_filter, mem_univ, true_and]
  rw [ext_rel]
  have ha : kap a D r a = none := by simp [kap]
  rw [ha, eq_comm, kap_none]
  constructor
  · rintro (h | ⟨h, hm⟩)
    · exact absurd h y.2
    · exact hm
  · intro hm; exact Or.inr ⟨y.2, hm⟩

theorem surj_kap (r : Setoid (Z a D)) : Function.Surjective (kap a D r) := by
  intro q
  rcases q with _ | q
  · exact ⟨a, by simp [kap]⟩
  · induction q using Quotient.inductionOn with
    | h z => exact ⟨z.1.1, kap_z a D r z⟩

theorem card_ext (r : Setoid (Z a D)) :
    Nat.card (Quotient (ext a D r)) = Nat.card (Quotient r) + 1 := by
  rw [ext, card_quot_ker _ (surj_kap a D r)]
  simp [Nat.card_eq_fintype_card, Fintype.card_option]

theorem ext_res (R : Setoid α) (hR : cl a R = D) : ext a D (res a D R) = R := by
  have memD : ∀ (y : α) (h : y ≠ a), (⟨y, h⟩ : Y a) ∈ D ↔ R a y := by
    intro y h; rw [← hR]; simp [cl]
  have inb : ∀ y : α, kap a D (res a D R) y = none ↔ R a y := by
    intro y
    rw [kap_none]
    constructor
    · rintro (h | ⟨h, hm⟩)
      · rw [h]
      · exact (memD y h).mp hm
    · intro hy
      by_cases h : y = a
      · exact Or.inl h
      · exact Or.inr ⟨h, (memD y h).mpr hy⟩
  ext x y
  rw [ext_rel]
  by_cases hx : R a x
  · by_cases hy : R a y
    · rw [(inb x).mpr hx, (inb y).mpr hy]
      simp only [true_iff]
      exact R.iseqv.trans (R.iseqv.symm hx) hy
    · rw [(inb x).mpr hx]
      constructor
      · intro h; exact absurd ((inb y).mp h.symm) hy
      · intro h; exact absurd (R.iseqv.trans hx h) hy
  · by_cases hy : R a y
    · rw [(inb y).mpr hy]
      constructor
      · intro h; exact absurd ((inb x).mp h) hx
      · intro h; exact absurd (R.iseqv.trans hy (R.iseqv.symm h)) hx
    · have hxa : x ≠ a := by rintro rfl; exact hx (R.iseqv.refl _)
      have hya : y ≠ a := by rintro rfl; exact hy (R.iseqv.refl _)
      have hxD : (⟨x, hxa⟩ : Y a) ∉ D := fun h => hx ((memD x hxa).mp h)
      have hyD : (⟨y, hya⟩ : Y a) ∉ D := fun h => hy ((memD y hya).mp h)
      have e1 := kap_z a D (res a D R) ⟨⟨x, hxa⟩, hxD⟩
      have e2 := kap_z a D (res a D R) ⟨⟨y, hya⟩, hyD⟩
      simp only at e1 e2
      rw [e1, e2, Option.some.injEq, Quotient.eq]
      rfl

theorem class_none (r : Setoid (Z a D)) (x : α) (hx : kap a D r x = none) :
    Nat.card {y : α // ext a D r x y} = D.card + 1 := by
  have e : ∀ y, ext a D r x y ↔ y ∈ insert a (D.map (Function.Embedding.subtype _)) := by
    intro y
    rw [ext_rel, hx, eq_comm, kap_none]
    simp only [mem_insert, mem_map, Function.Embedding.coe_subtype]
    constructor
    · rintro (h | ⟨h, hm⟩)
      · exact Or.inl h
      · exact Or.inr ⟨⟨y, h⟩, hm, rfl⟩
    · rintro (h | ⟨w, hw, rfl⟩)
      · exact Or.inl h
      · exact Or.inr ⟨w.2, hw⟩
  rw [Nat.card_congr (Equiv.subtypeEquivRight e), Nat.card_eq_fintype_card,
    Fintype.card_coe, card_insert_of_notMem, card_map]
  simp only [mem_map, Function.Embedding.coe_subtype, not_exists, not_and]
  intro w _ h; exact w.2 h

theorem class_some (r : Setoid (Z a D)) (z : Z a D) :
    Nat.card {y : α // ext a D r z.1.1 y} = Nat.card {w : Z a D // r z w} := by
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype,
    Fintype.card_subtype]
  symm
  refine Finset.card_bij (fun w _ => w.1.1) ?_ ?_ ?_
  · intro w hw
    simp only [mem_filter, mem_univ, true_and] at hw ⊢
    rw [ext_rel, kap_z, kap_z, Option.some.injEq, Quotient.eq]
    exact hw
  · intro w1 _ w2 _ h
    exact Subtype.ext (Subtype.ext h)
  · intro y hy
    simp only [mem_filter, mem_univ, true_and] at hy
    rw [ext_rel, kap_z] at hy
    have hn : kap a D r y ≠ none := by rw [← hy]; simp
    rw [Ne, kap_none] at hn
    push Not at hn
    have hya : y ≠ a := hn.1
    have hyD : (⟨y, hya⟩ : Y a) ∉ D := fun h => hn.2 hya h
    refine ⟨⟨⟨y, hya⟩, hyD⟩, ?_, rfl⟩
    simp only [mem_filter, mem_univ, true_and]
    have e2 := kap_z a D r ⟨⟨y, hya⟩, hyD⟩
    simp only at e2
    rw [e2, Option.some.injEq, Quotient.eq] at hy
    exact hy

theorem EB_ext_odd (r : Setoid (Z a D)) (h : EB (ext a D r)) : Odd D.card := by
  have := h a
  rw [class_none a D r a (by simp [kap])] at this
  rcases Nat.even_or_odd D.card with h1 | h1
  · exact absurd this (by rw [Nat.not_even_iff_odd]; exact h1.add_one)
  · exact h1

theorem EB_ext_iff (r : Setoid (Z a D)) (hD : Odd D.card) : EB (ext a D r) ↔ EB r := by
  constructor
  · intro h z
    have := h z.1.1
    rwa [class_some] at this
  · intro h x
    by_cases hx : kap a D r x = none
    · rw [class_none a D r x hx]; exact hD.add_one
    · rw [kap_none] at hx
      push Not at hx
      have hxa : x ≠ a := hx.1
      have hxD : (⟨x, hxa⟩ : Y a) ∉ D := fun hh => hx.2 hxa hh
      have := class_some a D r ⟨⟨x, hxa⟩, hxD⟩
      simp only at this
      rw [this]
      exact h _

theorem fiber_sum :
    ∑ R ∈ (univ.filter EB).filter (fun R : Setoid α => cl a R = D), (-1 : ℤ) ^ Nat.card (Quotient R)
      = if Odd D.card then -W (Z a D) else 0 := by
  split_ifs with hD
  · rw [W, ← Finset.sum_neg_distrib]
    refine Finset.sum_nbij' (res a D) (ext a D) ?_ ?_ ?_ ?_ ?_
    · intro R hR
      simp only [Finset.mem_coe, mem_filter, mem_univ, true_and] at hR ⊢
      have e := ext_res a D R hR.2
      have h1 := hR.1
      rw [← e] at h1
      exact (EB_ext_iff a D _ hD).mp h1
    · intro r hr
      simp only [Finset.mem_coe, mem_filter, mem_univ, true_and] at hr ⊢
      exact ⟨(EB_ext_iff a D r hD).mpr hr, cl_ext a D r⟩
    · intro R hR
      simp only [Finset.mem_coe, mem_filter, mem_univ, true_and] at hR
      exact ext_res a D R hR.2
    · intro r _
      exact res_ext a D r
    · intro R hR
      simp only [mem_filter, mem_univ, true_and] at hR
      conv_lhs => rw [← ext_res a D R hR.2]
      rw [card_ext, pow_succ]
      ring
  · apply Finset.sum_eq_zero
    intro R hR
    simp only [mem_filter, mem_univ, true_and] at hR
    exfalso
    have h1 := hR.1
    rw [← ext_res a D R hR.2] at h1
    exact hD (EB_ext_odd a D _ h1)

theorem W_split : W α = ∑ D : Finset (Y a), if Odd D.card then -W (Z a D) else 0 := by
  rw [W, ← Finset.sum_fiberwise (univ.filter EB) (cl a)]
  refine Finset.sum_congr rfl fun D _ => ?_
  rw [← fiber_sum a D]

end

theorem card_Y {α : Type} [Fintype α] (a : α) : Fintype.card (Y a) + 1 = Fintype.card α := by
  rw [Fintype.card_subtype, Finset.filter_ne' univ a, card_erase_of_mem (mem_univ a),
    Finset.card_univ]
  have := Fintype.card_pos_iff.mpr ⟨a⟩
  omega

theorem card_Z {α : Type} [Fintype α] (a : α) (D : Finset (Y a)) :
    Fintype.card (Z a D) = Fintype.card (Y a) - D.card := by
  rw [Fintype.card_subtype_compl, Fintype.card_coe]

theorem W_empty (α : Type) [Fintype α] (h : Fintype.card α = 0) : W α = 1 := by
  haveI : IsEmpty α := Fintype.card_eq_zero_iff.mp h
  have hEB : ∀ r : Setoid α, EB r := fun r x => isEmptyElim x
  have hq : ∀ r : Setoid α, Nat.card (Quotient r) = 0 := by
    intro r
    haveI : IsEmpty (Quotient r) := ⟨fun q => by
      induction q using Quotient.inductionOn with
      | h x => exact isEmptyElim x⟩
    exact Nat.card_of_isEmpty
  have hu : (univ : Finset (Setoid α)).card = 1 := by
    rw [Finset.card_univ, Fintype.card_eq_one_iff]
    refine ⟨⊥, fun s => Setoid.ext fun x => isEmptyElim x⟩
  rw [W, Finset.filter_true_of_mem (fun r _ => hEB r)]
  simp only [hq, pow_zero, sum_const, hu, one_smul]

theorem W_jet (m : ℕ) : ∀ (α : Type) [Fintype α], Fintype.card α = m →
    (W α : ℚ) = Lane2A260884.jet Lane2A260884.E m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro α _ hα
    rcases m with _ | m
    · rw [W_empty α hα, Lane2A260884.jet_E_zero]; simp
    · have hne : Nonempty α := Fintype.card_pos_iff.mp (by omega)
      obtain ⟨a⟩ := hne
      have hY : Fintype.card (Y a) = m := by have := card_Y a; omega
      rw [W_split a, Lane2A260884.jet_E_succ]
      push_cast
      have step : ∀ D : Finset (Y a),
          (if Odd D.card then -(W (Z a D) : ℚ) else 0)
            = (if Odd D.card then -Lane2A260884.jet Lane2A260884.E (m - D.card) else 0) := by
        intro D
        have hDle : D.card ≤ m := by rw [← hY]; exact Finset.card_le_univ D
        split_ifs with hD
        · rw [ih (m - D.card) (by omega) (Z a D) (by rw [card_Z, hY])]
        · rfl
      rw [Finset.sum_congr rfl (fun D _ => step D)]
      have hp := Finset.sum_powerset_apply_card
        (f := fun i => if Odd i then -Lane2A260884.jet Lane2A260884.E (m - i) else 0)
        (x := (univ : Finset (Y a)))
      rw [Finset.powerset_univ, Finset.card_univ, hY] at hp
      rw [hp]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [nsmul_eq_mul]

end Lane2A260884C

namespace Lane2A260884C

open Classical Finset OMA.S_oeis_a260884_c2

theorem count_eq (n : ℕ) : a n = (evenCount n : ℤ) - (oddCount n : ℤ) := by
  have hj := W_jet (2 * n) (Fin (2 * n)) (by simp)
  rw [Lane2A260884.a_eq_jet, ← hj, Rat.num_intCast, W]
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun r : Setoid (Fin (2 * n)) => Even (Nat.card (Quotient r)))]
  have h1 : ∀ r ∈ (univ.filter EB).filter (fun r : Setoid (Fin (2 * n)) => Even (Nat.card (Quotient r))),
      (-1 : ℤ) ^ Nat.card (Quotient r) = 1 := by
    intro r hr
    simp only [mem_filter] at hr
    exact hr.2.neg_one_pow
  have h2 : ∀ r ∈ (univ.filter EB).filter (fun r : Setoid (Fin (2 * n)) => ¬ Even (Nat.card (Quotient r))),
      (-1 : ℤ) ^ Nat.card (Quotient r) = -1 := by
    intro r hr
    simp only [mem_filter] at hr
    exact (Nat.not_even_iff_odd.mp hr.2).neg_one_pow
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2]
  simp only [sum_const]
  rw [evenCount, oddCount, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_subtype, Fintype.card_subtype, Finset.filter_filter, Finset.filter_filter]
  simp only [Nat.not_even_iff_odd, nsmul_eq_mul, mul_one, mul_neg, ← sub_eq_add_neg]
  rfl

end Lane2A260884C

theorem OMA.solution : type_of% @OMA.S_oeis_a260884_c2.main :=
  ⟨Lane2A260884C.count_eq, Lane2A260884P.parent_thm⟩
