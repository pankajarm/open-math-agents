import OMAStatements.S_oeis_a060699
import Mathlib

namespace OMA.P060699

theorem floor_of_bounds (A q : ℝ) (m : ℤ) (p1 r1 p2 r2 : ℕ) (hA : 1 ≤ A) (hm : 0 ≤ m)
    (hr1 : 0 < r1) (hr2 : 0 < r2) (h1 : (p1 : ℝ) / r1 ≤ q) (h2 : q ≤ (p2 : ℝ) / r2)
    (h3 : (m : ℝ) ^ r1 ≤ A ^ p1) (h4 : A ^ p2 < ((m : ℝ) + 1) ^ r2) : ⌊A ^ q⌋ = m := by
  have hA0 : 0 ≤ A := by linarith
  have hm' : (0 : ℝ) ≤ m := by exact_mod_cast hm
  rw [Int.floor_eq_iff]
  constructor
  · have e : (A ^ ((p1 : ℝ) / r1)) ^ r1 = A ^ p1 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hA0, div_mul_cancel₀ _ (by positivity),
        Real.rpow_natCast]
    have : (m : ℝ) ≤ A ^ ((p1 : ℝ) / r1) := by
      by_contra hc
      push Not at hc
      have := pow_lt_pow_left₀ hc (by positivity) (Nat.pos_iff_ne_zero.mp hr1)
      linarith
    exact this.trans (Real.rpow_le_rpow_of_exponent_le hA h1)
  · have e : (A ^ ((p2 : ℝ) / r2)) ^ r2 = A ^ p2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hA0, div_mul_cancel₀ _ (by positivity),
        Real.rpow_natCast]
    have : A ^ ((p2 : ℝ) / r2) < (m : ℝ) + 1 := by
      apply lt_of_pow_lt_pow_left₀ r2 (by positivity)
      rw [e]; exact h4
    exact (Real.rpow_le_rpow_of_exponent_le hA h2).trans_lt this

theorem term (A : ℝ) (h1 : (2.084551112207285611 : ℝ) ≤ A) (h2 : A < 2.084551112207285612)
    (n m p1 r1 p2 r2 : ℕ) (hr1 : 0 < r1) (hr2 : 0 < r2)
    (hq1 : (p1 : ℝ) / r1 ≤ (1.221 : ℝ) ^ n) (hq2 : (1.221 : ℝ) ^ n ≤ (p2 : ℝ) / r2)
    (hlo : m ^ r1 * (10 ^ 18) ^ p1 ≤ 2084551112207285611 ^ p1)
    (hhi : 2084551112207285612 ^ p2 < (m + 1) ^ r2 * (10 ^ 18) ^ p2) :
    ⌊A ^ ((1.221 : ℝ) ^ n)⌋ = (m : ℤ) := by
  have eLo : (2.084551112207285611 : ℝ) = (2084551112207285611 : ℝ) / 10 ^ 18 := by norm_num
  have eHi : (2.084551112207285612 : ℝ) = (2084551112207285612 : ℝ) / 10 ^ 18 := by norm_num
  rw [eLo] at h1
  rw [eHi] at h2
  have hA : 1 ≤ A := le_trans (by norm_num) h1
  apply floor_of_bounds A _ m p1 r1 p2 r2 hA (by positivity) hr1 hr2 hq1 hq2
  · have hl : ((m : ℤ) : ℝ) ^ r1 ≤ ((2084551112207285611 : ℝ) / 10 ^ 18) ^ p1 := by
      rw [div_pow, le_div_iff₀ (by positivity)]
      push_cast
      exact_mod_cast hlo
    exact hl.trans (pow_le_pow_left₀ (by positivity) h1 p1)
  · have hh : ((2084551112207285612 : ℝ) / 10 ^ 18) ^ p2 < (((m : ℤ) : ℝ) + 1) ^ r2 := by
      rw [div_pow, div_lt_iff₀ (by positivity)]
      push_cast
      exact_mod_cast hhi
    exact (pow_le_pow_left₀ (by linarith) h2.le p2).trans_lt hh

end OMA.P060699

open OMA.P060699 in
theorem OMA.solution : type_of% @OMA.S_oeis_a060699.main := by
  intro A h1 h2
  rw [show List.range 17 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16] from rfl]
  simp only [List.map_cons, List.map_nil, List.cons.injEq, Nat.reduceAdd]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  · exact_mod_cast term A h1 h2 1 2 1 1 4 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel)
  · exact_mod_cast term A h1 h2 2 2 1 1 82 55 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel)
  · exact_mod_cast term A h1 h2 3 3 3 2 11 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel)
  · exact_mod_cast term A h1 h2 4 5 11 5 7 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel)
  · exact_mod_cast term A h1 h2 5 7 8 3 11 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel)
  · exact_mod_cast term A h1 h2 6 11 23 7 10 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel)
  · exact_mod_cast term A h1 h2 7 19 89 22 53 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel)
  · exact_mod_cast term A h1 h2 8 37 59 12 84 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel)
  · exact_mod_cast term A h1 h2 9 83 193 32 380 63 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel)
  · exact_mod_cast term A h1 h2 10 223 81 11 221 30 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel)
  · exact_mod_cast term A h1 h2 11 739 1169 130 1178 131 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel)
  · exact_mod_cast term A h1 h2 12 3181 538 49 1087 99 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel)
  · exact_mod_cast term A h1 h2 13 18911 3070 229 3928 293 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel)
  · exact_mod_cast term A h1 h2 14 166679 3683 225 12735 778 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel)
  · exact_mod_cast term A h1 h2 15 2376391 11772 589 204541 10234 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel)
  · exact_mod_cast term A h1 h2 16 60953117 281469 11534 341477 13993 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel)
  · exact_mod_cast term A h1 h2 17 3202432763 1750042 58733 2895303 97169 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel)
