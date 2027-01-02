import OMAStatements.S_oeis_a258899_c2
import Mathlib

/-!
Proof of the completing edition of A258899. Part (i) is the proof now on upstream main
(proofs/oeis-a258899.lean, keeperxy's PR #252722, after Volkopat's PR #32865), with the namespace
renamed. Parts (ii) and (iii) compare coefficients in the product topology.
-/

namespace P1A258899

open OMA.S_oeis_a258899_c2 Nat Finset

-- Power periodicity as in A052895. Only the two endpoint divisors survive.
lemma P : ∀ n k d, k ≤ n → φ k ∣ d → ∀ a, a ^ (n + d) ≡ a ^ n [MOD k]
  | 0, _, _, _, _, _ => by simp_all
  | n + 1, k, _, _, ⟨t, rfl⟩, a => by
    by_cases h : a.Coprime k
    simpa [pow_add, pow_mul] using ((ModEq.pow_totient h).pow t).mul_left _
    obtain ⟨p, q, ⟨b, e⟩, c, rfl⟩ := Prime.not_coprime_iff_dvd.1 h
    have := ((P n c _ (by nlinarith [q.two_le])
      ((totient_dvd_of_dvd ⟨p, mul_comm ..⟩).mul_right t) a).mul_left b).mul_left' p
    grind

/-- From the proof on main: for `m ≥ 2k + 4` only the divisors `1` and `m` count mod `k`. -/
lemma cong_two (k : ℕ) (u : 1 ≤ k) : ∀ m, 2*k+4 ≤ m → a m ≡ 2+2^m [MOD k] := by
  have f (n d e : ℕ) (hn : 2*k+4 ≤ n) (h : d*e = n) (hd : d ≠ 1) (he : e ≠ 1) :
      d ! * e ! * k ∣ n ! := by
    have g : d+e+k ≤ n := by
      have ⟨_,_⟩ := mul_ne_zero_iff.mp (show d*e ≠ 0 by lia)
      obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ d by lia)
      obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ e by lia)
      nlinarith
    exact (Nat.mul_dvd_mul (factorial_mul_factorial_dvd_factorial_add d e)
      (dvd_factorial u le_rfl)).trans ((factorial_mul_factorial_dvd_factorial_add _ _).trans
      (factorial_dvd_factorial g))
  rintro (_|m) hm
  · lia
  rw [← ZMod.natCast_eq_natCast_iff,a]
  push_cast
  have sub : ({1,m+1} : Finset ℕ) ⊆ (m+1).divisors := by
    simp [insert_subset_iff,mem_divisors]
  rw [← sum_subset sub]
  · rw [sum_pair (by lia : 1 ≠ m+1)]
    simp [Nat.div_self (succ_pos _), Nat.div_self (factorial_pos _)]
  intro d hd hx
  have h := Nat.mul_div_cancel' (mem_divisors.mp hd).1
  simp at hx
  have t := f _ _ _ hm h hx.1 (by intro e; rw [e,mul_one] at h; exact hx.2 h)
  exact mul_eq_zero_of_right _ ((ZMod.natCast_eq_zero_iff _ _).2
    ((Nat.dvd_div_iff_mul_dvd ((dvd_mul_right _ _).trans t)).2 t))

theorem part1 :
    ∀ k : ℕ, 1 ≤ k → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → a (n + Nat.totient k) ≡ a n [MOD k] := by
  intro k u
  have g := cong_two k u
  refine ⟨2*k+4,fun n hn => ?_⟩
  exact (g _ (by lia)).trans (((ModEq.refl _).add (P n k _ (by lia) dvd_rfl 2)).trans (g n hn).symm)

/-- `d! (n/d)!` divides `n!` when `d ∣ n`. -/
lemma fact_dvd {n d : ℕ} (hn : 0 < n) (hd : d ∣ n) : d ! * (n / d) ! ∣ n ! := by
  obtain ⟨e, rfl⟩ := hd
  have hd0 : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
  have he0 : 0 < e := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
  rw [Nat.mul_div_cancel_left _ hd0]
  rcases Nat.lt_or_ge d 2 with h | h
  · obtain rfl : d = 1 := by lia
    simp
  rcases Nat.lt_or_ge e 2 with h' | h'
  · obtain rfl : e = 1 := by lia
    simp
  exact (factorial_mul_factorial_dvd_factorial_add d e).trans
    (factorial_dvd_factorial (by nlinarith))

/-- Bala's formula over ℝ: for `n ≥ 1`, `a(n)/n! = Sum_{d ∣ n} 2^d/(d! (n/d)!)`. -/
lemma a_div (n : ℕ) (hn : 0 < n) :
    (a n : ℝ) / (n ! : ℝ) = ∑ d ∈ n.divisors, (2 : ℝ) ^ d / ((d ! : ℝ) * ((n / d) ! : ℝ)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt hn
  simp only [zero_add, a]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdvd := fact_dvd (n := n + 1) (by lia) (Nat.dvd_of_mem_divisors hd)
  rw [Nat.cast_div hdvd (by positivity)]
  push_cast
  have : ((n + 1) ! : ℝ) ≠ 0 := by positivity
  field_simp

/-- A sum over `m < n` of terms supported on `m + 1 ∣ n` is a sum over the divisors of `n`. -/
lemma sum_range_dvd (n : ℕ) (g : ℕ → ℝ) :
    ∑ m ∈ Finset.range n, (if m + 1 ∣ n then g (m + 1) else 0) = ∑ d ∈ n.divisors, g d := by
  rw [Nat.divisors, Finset.sum_filter, Finset.sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel, add_comm 1]

open PowerSeries PowerSeries.WithPiTopology in
/-- Shared step: a family of series whose coefficients are `c m` at `x^0`, supported on
`m + 1 ∣ n` at `x^n`, with sum `e - 1` in degree `0` and Bala's sum in higher degrees. -/
lemma egf_of {F : ℕ → PowerSeries ℝ} {s : ℝ} (g : ℕ → ℕ → ℝ)
    (h0 : HasSum (fun m => coeff 0 (F m)) (s - 1))
    (hn : ∀ n m, 0 < n → coeff n (F m) = if m + 1 ∣ n then g n (m + 1) else 0)
    (hg : ∀ n, 0 < n → ∑ d ∈ n.divisors, g n d = (a n : ℝ) / (n ! : ℝ)) :
    Summable F ∧ egf = C (2 - s) + ∑' m, F m := by
  have H : HasSum F (egf - C (2 - s)) := by
    rw [hasSum_iff_hasSum_coeff]
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · have : coeff 0 (egf - C (2 - s)) = s - 1 := by
        rw [map_sub, coeff_C, if_pos rfl, egf, coeff_mk]
        simp [a]
        ring
      rw [this]
      exact h0
    · have : coeff n (egf - C (2 - s)) = (a n : ℝ) / (n ! : ℝ) := by
        simp [egf, coeff_C, hpos.ne']
      rw [this, ← hg n hpos, ← sum_range_dvd]
      simp_rw [hn n _ hpos]
      refine hasSum_sum_of_ne_finset_zero fun m hm => ?_
      rw [if_neg]
      intro hdvd
      have := Nat.le_of_dvd hpos hdvd
      simp at hm
      lia
  refine ⟨H.summable, ?_⟩
  rw [H.tsum_eq]
  ring

lemma exp_sub_one (x : ℝ) :
    HasSum (fun m : ℕ => x ^ (m + 1) / ((m + 1) ! : ℝ)) (Real.exp x - 1) := by
  have h := NormedSpace.expSeries_div_hasSum_exp x
  rw [← Real.exp_eq_exp_ℝ] at h
  simpa using (hasSum_nat_add_iff' 1).mpr h

open PowerSeries PowerSeries.WithPiTopology in
theorem part2 : Summable nameTerm ∧ egf = C (2 - Real.exp 2) + ∑' m, nameTerm m := by
  refine egf_of (fun n d => (2 : ℝ) ^ d / ((d ! : ℝ) * ((n / d) ! : ℝ))) ?_ ?_ ?_
  · convert exp_sub_one 2 using 1
    funext m
    simp [nameTerm]
  · intro n m _
    simp only [nameTerm, map_smul, coeff_subst_X_pow (Nat.succ_ne_zero m), coeff_exp]
    split_ifs <;> simp; field_simp
  · intro n hn
    exact (a_div n hn).symm

open PowerSeries PowerSeries.WithPiTopology in
theorem part3 : Summable formulaTerm ∧ egf = C (2 - Real.exp 1) + ∑' m, formulaTerm m := by
  refine egf_of (fun n d => (2 : ℝ) ^ (n / d) / ((d ! : ℝ) * ((n / d) ! : ℝ))) ?_ ?_ ?_
  · convert exp_sub_one 1 using 1
    funext m
    simp [formulaTerm]
  · intro n m _
    simp only [formulaTerm, map_smul, coeff_subst_X_pow (Nat.succ_ne_zero m), coeff_rescale,
      coeff_exp]
    split_ifs <;> simp; field_simp
  · intro n hn
    rw [a_div n hn, ← Nat.sum_div_divisors]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [Nat.div_div_self (Nat.dvd_of_mem_divisors hd) hn.ne', mul_comm]

/-- The example modulo 11: the residues for n = 0..40, and period 10 from n = 11 on, not before. -/
theorem part4 :
    (List.range 41).map (fun n => a n % 11) =
      [1, 2, 6, 10, 9, 1, 5, 9, 8, 7, 10, 4, 6, 10, 7, 1, 0, 9, 5, 8, 3, 4, 6, 10, 7, 1, 0, 9, 5,
        8, 3, 4, 6, 10, 7, 1, 0, 9, 5, 8, 3] ∧
    (∀ n : ℕ, 11 ≤ n → a (n + 10) ≡ a n [MOD 11]) ∧ ¬ (a 20 ≡ a 10 [MOD 11]) := by
  refine ⟨by decide +kernel, fun n hn => ?_, by decide +kernel⟩
  rcases Nat.lt_or_ge n 26 with h | h
  · have hc : ∀ n ∈ Finset.Icc 11 25, a (n + 10) % 11 = a n % 11 := by decide +kernel
    exact hc n (Finset.mem_Icc.mpr ⟨hn, by lia⟩)
  have h11 : φ 11 = 10 := Nat.totient_prime (by norm_num)
  exact (cong_two 11 (by norm_num) _ (by lia)).trans
    (((ModEq.refl _).add (P n 11 10 (by lia) (by rw [h11]) 2)).trans
      (cong_two 11 (by norm_num) n (by lia)).symm)

end P1A258899

theorem OMA.solution : type_of% @OMA.S_oeis_a258899_c2.main :=
  ⟨P1A258899.part1, P1A258899.part2, P1A258899.part3, P1A258899.part4⟩
