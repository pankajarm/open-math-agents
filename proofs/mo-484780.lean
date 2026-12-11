import OMAStatements.S_mo_484780
import Mathlib

namespace OMA.W260

noncomputable def dig (k : ℕ) : ℝ := if k.Prime then 4 else 1

lemma dig_pos (k : ℕ) : 0 < dig k := by unfold dig; split_ifs <;> norm_num

lemma dig_le (k : ℕ) : dig k ≤ 4 := by unfold dig; split_ifs <;> norm_num

lemma geo_eq : ∑' k : ℕ, (4 : ℝ) / 8 ^ (k + 1) = 4 / 7 := by
  have h : ∀ k : ℕ, (4 : ℝ) / 8 ^ (k + 1) = (1 / 2) * (1 / 8) ^ k := by
    intro k; rw [one_div_pow, pow_succ]; field_simp; ring
  simp_rw [h]
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

lemma geo_summable : Summable (fun k : ℕ => (4 : ℝ) / 8 ^ (k + 1)) := by
  have h : ∀ k : ℕ, (4 : ℝ) / 8 ^ (k + 1) = (1 / 2) * (1 / 8) ^ k := by
    intro k; rw [one_div_pow, pow_succ]; field_simp; ring
  simp_rw [h]
  exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _

lemma summ (z : ℕ) : Summable (fun k : ℕ => dig (k + z) / 8 ^ (k + 1)) := by
  refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) geo_summable
  · exact div_nonneg (dig_pos _).le (by positivity)
  · exact div_le_div_of_nonneg_right (dig_le _) (by positivity)

noncomputable def tl (z : ℕ) : ℝ := ∑' k : ℕ, dig (k + z) / 8 ^ (k + 1)

lemma tl_nonneg (z : ℕ) : 0 ≤ tl z :=
  tsum_nonneg fun k => div_nonneg (dig_pos _).le (by positivity)

lemma tl_le (z : ℕ) : tl z ≤ 4 / 7 := by
  rw [← geo_eq]
  exact (summ z).tsum_le_tsum (fun k => div_le_div_of_nonneg_right (dig_le _) (by positivity))
    geo_summable

lemma tl_succ (z : ℕ) : tl z = dig z / 8 + tl (z + 1) / 8 := by
  unfold tl
  rw [(summ z).tsum_eq_zero_add]
  congr 1
  · simp
  · rw [← tsum_div_const]
    congr 1; ext k
    rw [show k + 1 + z = k + (z + 1) by ring, pow_succ (8:ℝ) (k + 1)]
    field_simp

lemma dig_int (k : ℕ) : ∃ m : ℤ, dig k = m := by
  unfold dig; split_ifs
  · exact ⟨4, by norm_num⟩
  · exact ⟨1, by norm_num⟩

lemma shift (z : ℕ) : ∃ M : ℤ, (8 : ℝ) ^ z * tl 0 = M + tl z := by
  induction z with
  | zero => exact ⟨0, by simp⟩
  | succ z ih =>
    obtain ⟨M, hM⟩ := ih
    obtain ⟨m, hm⟩ := dig_int z
    refine ⟨8 * M + m, ?_⟩
    rw [pow_succ, mul_comm _ (8:ℝ), mul_assoc, hM, tl_succ z, hm]
    push_cast; ring

lemma tl_bounds (z : ℕ) : dig z / 8 ≤ tl z ∧ tl z ≤ dig z / 8 + 1 / 14 := by
  rw [tl_succ z]
  have h1 := tl_nonneg (z + 1)
  have h2 := tl_le (z + 1)
  constructor <;> linarith

lemma pp_eq (x : ℝ) : OMA.S_mo_484780.positivePart x = max x 0 := by
  unfold OMA.S_mo_484780.positivePart
  rw [Real.sqrt_sq_eq_abs]
  rcases le_total x 0 with h | h
  · rw [abs_of_nonpos h, max_eq_right h]; ring
  · rw [abs_of_nonneg h, max_eq_left h]; ring

end OMA.W260

open OMA.W260 in
theorem OMA.solution : type_of% @OMA.S_mo_484780.main := by
  refine ⟨tl 0, fun z => ?_⟩
  unfold OMA.S_mo_484780.primeZero
  rw [pp_eq, pp_eq]
  rcases lt_or_ge z 0 with hz | hz
  · have hpos : (0 : ℝ) < -(z : ℝ) := by
      have : (z : ℝ) < 0 := by exact_mod_cast hz
      linarith
    constructor
    · intro h
      have h1 : 0 ≤ max (Real.sin (2 * Real.pi * (8:ℝ) ^ (z:ℝ) * tl 0)) 0 := le_max_right _ _
      have h2 : 0 < max (-(z:ℝ)) 0 := lt_max_of_lt_left hpos
      linarith
    · rintro ⟨h, _⟩; omega
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hz
    have hk : ((k : ℤ) : ℝ) = (k : ℝ) := by push_cast; rfl
    rw [hk, Real.rpow_natCast]
    have h0 : max (-(k:ℝ)) 0 = 0 := max_eq_right (by have := Nat.cast_nonneg (α := ℝ) k; linarith)
    rw [h0, add_zero]
    obtain ⟨M, hM⟩ := shift k
    have hs : Real.sin (2 * Real.pi * (8:ℝ) ^ k * tl 0) = Real.sin (2 * Real.pi * tl k) := by
      rw [mul_assoc, hM, mul_add, add_comm, ← Real.sin_add_int_mul_two_pi (2 * Real.pi * tl k) M]
      ring_nf
    rw [hs]
    simp only [Int.toNat_natCast]
    have hb := tl_bounds k
    have hpi := Real.pi_pos
    constructor
    · intro h
      refine ⟨hz, ?_⟩
      by_contra hp
      have hd : dig k = 1 := by unfold dig; rw [if_neg hp]
      rw [hd] at hb
      have : 0 < Real.sin (2 * Real.pi * tl k) := by
        apply Real.sin_pos_of_pos_of_lt_pi
        · nlinarith
        · nlinarith
      have : max (Real.sin (2 * Real.pi * tl k)) 0 ≠ 0 := by
        rw [max_eq_left this.le]; exact this.ne'
      exact this h
    · rintro ⟨_, hp⟩
      have hd : dig k = 4 := by unfold dig; rw [if_pos hp]
      rw [hd] at hb
      have : Real.sin (2 * Real.pi * tl k) ≤ 0 := by
        rw [← Real.sin_sub_two_pi]
        apply Real.sin_nonpos_of_nonpos_of_neg_pi_le
        · nlinarith
        · nlinarith
      exact max_eq_right this
