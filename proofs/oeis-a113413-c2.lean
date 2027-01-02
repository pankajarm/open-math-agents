import OMAStatements.S_oeis_a113413_c2
import Mathlib

open Finset

-- Part (i) is the proof on upstream main, proofs/oeis-a113413.lean, by @ivillar (PR 49876),
-- copied with its namespaces renamed. Part (ii) is new.

/-! Put j = n - k >= 1. The coefficient of t^0 in M(k+1, t) is 0, so
(Sum_{i=2..k+2} [t^(i-1)] M(k+1, t) * j^(i-2)) * j = M(k+1, j), and
M(k+1, j) = k! * Sum_{i=1..k+1} i*2^i*C(k+1,i)*C(j,i) since descPochhammer(t, i) at t = j is
j!/(j-i)! = i! C(j, i). It remains to show
j * (D(n,k) + D(n-1,k)) = Sum_i i*2^i*C(k+1,i)*C(j,i), which follows from Pascal's rule
C(m+1,i+1) = C(m,i) + C(m,i+1) and (j+1)*C(j,i) = C(j+1,i+1)*(i+1), after peeling off the
terms i = 0 of the sums and one index shift. -/

namespace A113413C2.Parent

open OMA.S_oeis_a113413_c2 Polynomial

theorem core (k j : ℕ) :
    (j + 1) * ((∑ i ∈ range (j + 1 + 1), (j + 1).choose i * k.choose i * 2 ^ i) +
      ∑ i ∈ range (j + 1), j.choose i * k.choose i * 2 ^ i) =
    ∑ i ∈ Icc 1 (k + 1), i * 2 ^ i * (k + 1).choose i * (j + 1).choose i := by
  have e1 : ∑ i ∈ range (j + 1 + 1), (j + 1).choose i * k.choose i * 2 ^ i =
      ∑ i ∈ range (j + k + 1 + 1), (j + 1).choose i * k.choose i * 2 ^ i := by
    apply sum_subset (Finset.range_subset_range.mpr (by omega))
    intro i _ hni
    rw [mem_range] at hni
    rw [Nat.choose_eq_zero_of_lt (by omega : j + 1 < i)]
    simp
  have e2 : ∑ i ∈ range (j + 1), j.choose i * k.choose i * 2 ^ i =
      ∑ i ∈ range (j + k + 1 + 1), j.choose i * k.choose i * 2 ^ i := by
    apply sum_subset (Finset.range_subset_range.mpr (by omega))
    intro i _ hni
    rw [mem_range] at hni
    rw [Nat.choose_eq_zero_of_lt (by omega : j < i)]
    simp
  have e3 : ∑ i ∈ Icc 1 (k + 1), i * 2 ^ i * (k + 1).choose i * (j + 1).choose i =
      ∑ i ∈ range (j + k + 1 + 1), i * 2 ^ i * (k + 1).choose i * (j + 1).choose i := by
    apply sum_subset
    · grind
    · grind
  rw [e1, e2, e3, sum_range_succ', sum_range_succ' _ (j + k + 1),
    sum_range_succ' _ (j + k + 1)]
  -- the summands after the shift
  have h1 : ∀ i, (j + 1).choose (i + 1) * k.choose (i + 1) * 2 ^ (i + 1) =
      j.choose i * k.choose (i + 1) * 2 ^ (i + 1) +
        j.choose (i + 1) * k.choose (i + 1) * 2 ^ (i + 1) := by
    intro i
    rw [Nat.choose_succ_succ]
    ring
  have h3 : ∀ i, (i + 1) * 2 ^ (i + 1) * (k + 1).choose (i + 1) * (j + 1).choose (i + 1) =
      (j + 1) * (2 ^ (i + 1) * k.choose i * j.choose i +
        j.choose i * k.choose (i + 1) * 2 ^ (i + 1)) := by
    intro i
    have h := Nat.add_one_mul_choose_eq j i
    rw [show (i + 1) * 2 ^ (i + 1) * (k + 1).choose (i + 1) * (j + 1).choose (i + 1) =
      2 ^ (i + 1) * (k + 1).choose (i + 1) * ((j + 1).choose (i + 1) * (i + 1)) by ring, ← h,
      Nat.choose_succ_succ k i]
    ring
  simp only [h1, h3, sum_add_distrib, ← mul_sum]
  -- the index shift for the sum of 2^(i+1) C(k,i) C(j,i)
  have hs : ∑ i ∈ range (j + k + 1), 2 ^ (i + 1) * k.choose i * j.choose i =
      2 * ∑ i ∈ range (j + k + 1), j.choose (i + 1) * k.choose (i + 1) * 2 ^ (i + 1) + 2 := by
    have hA := sum_range_succ (fun i => 2 ^ (i + 1) * k.choose i * j.choose i) (j + k + 1)
    have hB := sum_range_succ' (fun i => 2 ^ (i + 1) * k.choose i * j.choose i) (j + k + 1)
    have hz : 2 ^ (j + k + 1 + 1) * k.choose (j + k + 1) * j.choose (j + k + 1) = 0 := by grind
    simp only [hz, Nat.add_zero] at hA
    rw [← hA, hB, mul_sum]
    congr 1
    · apply sum_congr rfl
      intro i _
      ring
    · simp
  rw [hs]
  simp
  ring

theorem M_natDegree (m : ℕ) : (M (m + 1)).natDegree ≤ m + 1 := by
  rw [M, if_neg (by omega)]
  apply natDegree_sum_le_of_forall_le
  intro i hi
  calc (C (((m + 1 - 1).factorial * i * 2 ^ i * (m + 1).choose i : ℕ) / (i.factorial : ℚ)) *
        descPochhammer ℚ i).natDegree ≤ (descPochhammer ℚ i).natDegree := natDegree_C_mul_le _ _
    _ = i := descPochhammer_natDegree ℚ i
    _ ≤ m + 1 := (Finset.mem_Icc.mp hi).2

theorem M_coeff_zero (m : ℕ) : (M (m + 1)).coeff 0 = 0 := by
  rw [coeff_zero_eq_eval_zero, M, if_neg (by omega), eval_finsetSum]
  apply sum_eq_zero
  intro i hi
  have hi1 : i ≠ 0 := by grind
  simp_all

theorem M_eval (m j : ℕ) : (M (m + 1)).eval (j : ℚ) =
    (m.factorial : ℚ) * ∑ i ∈ Icc 1 (m + 1),
      ((i * 2 ^ i * (m + 1).choose i * j.choose i : ℕ) : ℚ) := by
  rw [M, if_neg (by omega), eval_finsetSum, mul_sum]
  apply sum_congr rfl
  intro i _
  rw [eval_mul, eval_C, descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose,
    show m + 1 - 1 = m by omega]
  have hf : (i.factorial : ℚ) ≠ 0 := by positivity
  push_cast
  field_simp

end A113413C2.Parent

namespace A113413C2

open OMA.S_oeis_a113413_c2 Polynomial A113413C2.Parent in
/-- The former edition's statement, with the former edition's proof. -/
theorem parent_main : ∀ n k : ℕ, k < n →
    (T n k : ℚ) = (∑ i ∈ Finset.Icc 2 (k + 2), A137513 (k + 2) i * ((n - k : ℕ) : ℚ) ^ (i - 2)) /
      (k.factorial : ℚ) := by
  intro n k hk
  obtain ⟨j, rfl⟩ : ∃ j, n = k + (j + 1) := ⟨n - k - 1, by omega⟩
  have hnk : k + (j + 1) - k = j + 1 := by omega
  rw [hnk]
  set x : ℚ := ((j + 1 : ℕ) : ℚ) with hx
  have hx0 : x ≠ 0 := by grind
  have hk0 : (k.factorial : ℚ) ≠ 0 := by positivity
  -- the sum as an evaluation of M(k+1)
  have hre : ∑ i ∈ Icc 2 (k + 2), A137513 (k + 2) i * x ^ (i - 2) =
      ∑ l ∈ range (k + 1), (M (k + 1)).coeff (l + 1) * x ^ l := by
    rw [show Icc 2 (k + 2) = Ico 2 (k + 3) by
      ext i; simp only [mem_Icc, mem_Ico]; omega, sum_Ico_eq_sum_range,
      show k + 3 - 2 = k + 1 by omega]
    apply sum_congr rfl
    intro l _
    rw [A137513, show k + 2 - 1 = k + 1 by omega, show 2 + l - 1 = l + 1 by omega,
      show 2 + l - 2 = l by omega]
  have hev : (∑ l ∈ range (k + 1), (M (k + 1)).coeff (l + 1) * x ^ l) * x =
      (M (k + 1)).eval x := by
    rw [eval_eq_sum_range' (by have := M_natDegree k; omega : (M (k + 1)).natDegree < k + 1 + 1),
      sum_range_succ' (fun i => (M (k + 1)).coeff i * x ^ i) (k + 1), M_coeff_zero,
      sum_mul]
    simp only [zero_mul, add_zero]
    apply sum_congr rfl
    intro l _
    ring
  have hval := M_eval k (j + 1)
  rw [← hx] at hval
  have hT : (j + 1) * T (k + (j + 1)) k =
      ∑ i ∈ Icc 1 (k + 1), i * 2 ^ i * (k + 1).choose i * (j + 1).choose i := by
    rw [← core k j]
    congr 1
    unfold T D
    rw [if_pos (by omega), if_neg (by omega), if_pos (by omega), hnk,
      show k + (j + 1) - 1 - k = j by omega]
  have hTq : (x * (T (k + (j + 1)) k : ℚ)) =
      ∑ i ∈ Icc 1 (k + 1), ((i * 2 ^ i * (k + 1).choose i * (j + 1).choose i : ℕ) : ℚ) := by
    rw [hx]
    exact_mod_cast hT
  rw [hre, eq_div_iff hk0]
  apply mul_right_cancel₀ hx0
  rw [hev, hval, ← hTq]
  ring

end A113413C2

namespace A113413C2.New

open OMA.S_oeis_a113413_c2 PowerSeries

theorem I_eq : ((1 : PowerSeries ℚ) - PowerSeries.X)⁻¹ = PowerSeries.mk 1 := by
  rw [PowerSeries.inv_eq_iff_mul_eq_one]
  · exact mk_one_mul_one_sub_eq_one ℚ
  · simp

theorem I_mul : (1 - PowerSeries.X : PowerSeries ℚ) * PowerSeries.mk 1 = 1 := by
  rw [mul_comm]; exact mk_one_mul_one_sub_eq_one ℚ

theorem coeff_Ipow (d m : ℕ) : coeff m ((PowerSeries.mk 1 : PowerSeries ℚ) ^ (d + 1)) = (d + m).choose d := by
  rw [mk_one_pow_eq_mk_choose_add, coeff_mk]

theorem coeff_XI (a d n : ℕ) :
    coeff n ((PowerSeries.X : PowerSeries ℚ) ^ a * (PowerSeries.mk 1) ^ (d + 1)) =
      if a ≤ n then ((d + (n - a)).choose d : ℚ) else 0 := by
  rw [coeff_X_pow_mul']
  split_ifs <;> simp [coeff_Ipow]

theorem coeff_natCast_mul' (m n : ℕ) (f : PowerSeries ℚ) :
    coeff n ((m : PowerSeries ℚ) * f) = (m : ℚ) * coeff n f := by
  rw [← map_natCast (C (R := ℚ)) m, coeff_C_mul]

/-- The column series `X^k (1+X)^k (1-X)^-(k+1)`. -/
theorem col (k : ℕ) :
    (PowerSeries.X : PowerSeries ℚ) ^ k * (1 + PowerSeries.X) ^ k * (PowerSeries.mk 1) ^ (k + 1) =
      ∑ j ∈ Finset.range (k + 1), ((k.choose j * 2 ^ j : ℕ) : PowerSeries ℚ) *
        (PowerSeries.X ^ (k + j) * (PowerSeries.mk 1) ^ (j + 1)) := by
  have h1 : (1 + PowerSeries.X : PowerSeries ℚ) = 2 * PowerSeries.X + (1 - PowerSeries.X) := by
    ring
  rw [h1, add_pow, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hsplit : (mk 1 : PowerSeries ℚ) ^ (k + 1) = (PowerSeries.mk 1) ^ (k - j) * (PowerSeries.mk 1) ^ (j + 1) := by
    rw [← pow_add]; congr 1; omega
  have hc : (1 - PowerSeries.X : PowerSeries ℚ) ^ (k - j) * (PowerSeries.mk 1) ^ (k - j) = 1 := by
    rw [← mul_pow, I_mul, one_pow]
  rw [hsplit]
  push_cast
  linear_combination (PowerSeries.X ^ k * (2 * PowerSeries.X) ^ j * (k.choose j : PowerSeries ℚ) *
    (PowerSeries.mk 1) ^ (j + 1)) * hc

theorem coeff_col (n k : ℕ) :
    coeff n ((PowerSeries.X : PowerSeries ℚ) ^ k * (1 + PowerSeries.X) ^ k * (PowerSeries.mk 1) ^ (k + 1)) =
      (D n k : ℚ) := by
  rw [col, map_sum]
  simp only [coeff_natCast_mul', coeff_XI]
  unfold D
  split_ifs with hk
  · push_cast
    rw [Finset.sum_congr rfl (g := fun j => ((k.choose j : ℚ) * 2 ^ j) *
        (((n - k).choose j : ℕ) : ℚ))]
    · have e1 : ∑ j ∈ Finset.range (k + 1), ((k.choose j : ℚ) * 2 ^ j) * (((n - k).choose j : ℕ) : ℚ)
          = ∑ j ∈ Finset.range (n + k + 1), ((k.choose j : ℚ) * 2 ^ j) * (((n - k).choose j : ℕ) : ℚ) := by
        apply Finset.sum_subset (Finset.range_subset_range.mpr (by omega))
        intro i _ hi
        rw [Finset.mem_range] at hi
        rw [Nat.choose_eq_zero_of_lt (by omega : k < i)]; simp
      have e2 : ∑ j ∈ Finset.range (n - k + 1), ((n - k).choose j : ℚ) * (k.choose j : ℚ) * 2 ^ j
          = ∑ j ∈ Finset.range (n + k + 1), ((n - k).choose j : ℚ) * (k.choose j : ℚ) * 2 ^ j := by
        apply Finset.sum_subset (Finset.range_subset_range.mpr (by omega))
        intro i _ hi
        rw [Finset.mem_range] at hi
        rw [Nat.choose_eq_zero_of_lt (by omega : n - k < i)]; simp
      rw [e1, e2]
      apply Finset.sum_congr rfl
      intro j _; ring
    · intro j _
      split_ifs with h
      · rw [show j + (n - (k + j)) = n - k by omega]
      · rw [Nat.choose_eq_zero_of_lt (by omega : n - k < j)]; simp
  · apply Finset.sum_eq_zero
    intro j _
    rw [if_neg (by omega)]; simp

theorem riordan_eq (n k : ℕ) : riordan n k = (T n k : ℚ) := by
  unfold riordan
  rw [I_eq]
  have h : ((1 + PowerSeries.X) * PowerSeries.mk 1 * (PowerSeries.X * (1 + PowerSeries.X) * PowerSeries.mk 1) ^ k :
      PowerSeries ℚ) = (1 + PowerSeries.X) *
        (PowerSeries.X ^ k * (1 + PowerSeries.X) ^ k * (PowerSeries.mk 1) ^ (k + 1)) := by
    rw [mul_pow, mul_pow]; ring
  rw [h, add_mul, one_mul, map_add, coeff_col]
  unfold T
  push_cast
  congr 1
  rcases n with _ | m
  · simp
  · rw [coeff_succ_X_mul, coeff_col]; simp

theorem choose_X (d : ℕ) :
    Ring.choose (Polynomial.X : Polynomial ℚ) d =
      Polynomial.C ((d.factorial : ℚ)⁻¹) * descPochhammer ℚ d := by
  have h := Ring.descPochhammer_eq_factorial_smul_choose (Polynomial.X : Polynomial ℚ) d
  have h2 : (descPochhammer ℤ d).smeval (Polynomial.X : Polynomial ℚ) = descPochhammer ℚ d := by
    rw [← Polynomial.aeval_eq_smeval, ← descPochhammer_map (algebraMap ℤ ℚ),
      ← Polynomial.aeval_map_algebraMap ℚ, Polynomial.aeval_X_left_apply]
  rw [h2, nsmul_eq_mul] at h
  rw [h, ← mul_assoc, ← Polynomial.C_eq_natCast, ← Polynomial.C_mul,
    inv_mul_cancel₀ (by positivity), Polynomial.C_1, one_mul]

theorem u_eq : ((1 + PowerSeries.X) * (1 - PowerSeries.X)⁻¹ - 1 : PowerSeries ℚ) =
    2 * PowerSeries.X * PowerSeries.mk 1 := by
  rw [I_eq]; linear_combination I_mul

/-- `[x^n] u^d` for `u = 2x/(1-x)`. -/
theorem coeff_upow (n d : ℕ) :
    coeff n ((2 * PowerSeries.X * PowerSeries.mk 1 : PowerSeries ℚ) ^ d) =
      if d = 0 then (if n = 0 then 1 else 0) else
        if d ≤ n then (2 : ℚ) ^ d * ((n - 1).choose (d - 1) : ℚ) else 0 := by
  rcases d with _ | e
  · simp [coeff_one]
  · have : (2 * PowerSeries.X * PowerSeries.mk 1 : PowerSeries ℚ) ^ (e + 1) =
        C ((2 : ℚ) ^ (e + 1)) * (PowerSeries.X ^ (e + 1) * (PowerSeries.mk 1) ^ (e + 1)) := by
      rw [mul_pow, mul_pow, map_pow, show (C (2 : ℚ) : PowerSeries ℚ) = 2 from map_ofNat C 2]; ring
    rw [this, coeff_C_mul, coeff_XI]
    simp only [Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel]
    split_ifs with h
    · rw [show e + (n - (e + 1)) = n - 1 by omega]
    · simp

theorem coeff_mlEGF (n : ℕ) :
    coeff n mlEGF = ∑ d ∈ Finset.range (n + 1), Ring.choose (Polynomial.X : Polynomial ℚ) d *
      Polynomial.C (coeff n ((2 * PowerSeries.X * PowerSeries.mk 1 : PowerSeries ℚ) ^ d)) := by
  have hs : HasSubst (PowerSeries.map Polynomial.C
      ((1 + PowerSeries.X) * (1 - PowerSeries.X)⁻¹ - 1 : PowerSeries ℚ)) := by
    apply HasSubst.of_constantCoeff_zero'
    rw [u_eq]; simp
  unfold mlEGF
  rw [coeff_subst' hs, u_eq]
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.range (n + 1))]
  · apply Finset.sum_congr rfl
    intro d _
    rw [binomialSeries_coeff, ← map_pow, coeff_map, smul_eq_mul, smul_eq_mul, mul_one]
  · intro d hd
    rw [Function.mem_support] at hd
    rw [Finset.coe_range, Set.mem_Iio]
    by_contra hnd
    apply hd
    rw [← map_pow, coeff_map, coeff_upow]
    split_ifs <;> first | omega | simp

theorem ML_eq (n : ℕ) : mittagLeffler n = M n := by
  unfold mittagLeffler M
  rw [coeff_mlEGF]
  split_ifs with hn
  · subst hn; simp [coeff_upow]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [Finset.sum_range_succ']
    simp only [coeff_upow, if_neg hn, if_true, Polynomial.C_0, mul_zero, add_zero]
    rw [Finset.mul_sum, show Finset.Icc 1 (m + 1) = Finset.Ico 1 (m + 1 + 1) by
      ext i; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega, Finset.sum_Ico_eq_sum_range,
      show m + 1 + 1 - 1 = m + 1 by omega]
    apply Finset.sum_congr rfl
    intro e he
    rw [Finset.mem_range] at he
    simp only [Nat.add_one_ne_zero, if_false]
    rw [if_pos (by omega), choose_X, show 1 + e = e + 1 by omega,
      show m + 1 - 1 = m by omega, show e + 1 - 1 = e by omega]
    have hf : ((e + 1).factorial : ℚ) ≠ 0 := by positivity
    have key' : ((m + 1 : ℕ) : ℚ) * (m.choose e : ℚ) = ((m + 1).choose (e + 1) : ℚ) * (e + 1) := by
      exact_mod_cast Nat.add_one_mul_choose_eq m e
    have hsc : ((m + 1).factorial : ℚ) * (((e + 1).factorial : ℚ)⁻¹ * (2 ^ (e + 1) * (m.choose e : ℚ))) =
        ((m.factorial * (e + 1) * 2 ^ (e + 1) * (m + 1).choose (e + 1) : ℕ) : ℚ) /
          ((e + 1).factorial : ℚ) := by
      rw [Nat.factorial_succ]
      push_cast
      field_simp
      push_cast at key'
      linear_combination key'
    rw [← Polynomial.C_eq_natCast, ← hsc]
    simp only [map_mul]
    ring
end A113413C2.New

open OMA.S_oeis_a113413_c2 A113413C2 A113413C2.New in
theorem OMA.solution : type_of% @OMA.S_oeis_a113413_c2.main := by
  refine ⟨parent_main, riordan_eq, ML_eq, ?_⟩
  intro n k hk
  have hA : ∀ r c, A137513egf r c = A137513 r c := by
    intro r c
    unfold A137513egf A137513
    rw [ML_eq]
  simp only [hA, riordan_eq]
  exact parent_main n k hk
