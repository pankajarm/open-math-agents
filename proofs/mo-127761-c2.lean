import OMAStatements.S_mo_127761_c2
import Mathlib

namespace GrowthTwo

open OMA.S_mo_127761_c2

lemma entry_le (A : Matrix (Fin 2) (Fin 2) ℝ) :
    |A 0 0| ≤ maxEntry A ∧ |A 0 1| ≤ maxEntry A ∧ |A 1 0| ≤ maxEntry A ∧ |A 1 1| ≤ maxEntry A := by
  unfold maxEntry
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact le_trans (le_max_left _ _) (le_max_left _ _)
  · exact le_trans (le_max_right _ _) (le_max_left _ _)
  · exact le_trans (le_max_left _ _) (le_max_right _ _)
  · exact le_trans (le_max_right _ _) (le_max_right _ _)

lemma maxEntry_pos (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : A ≠ 0) : 0 < maxEntry A := by
  obtain ⟨h1, h2, h3, h4⟩ := entry_le A
  by_contra h
  push_neg at h
  apply hA
  ext i j
  fin_cases i <;> fin_cases j <;> simp
  · exact abs_nonpos_iff.mp (le_trans h1 h)
  · exact abs_nonpos_iff.mp (le_trans h2 h)
  · exact abs_nonpos_iff.mp (le_trans h3 h)
  · exact abs_nonpos_iff.mp (le_trans h4 h)

lemma ratio_bounds (M x : ℝ) (hM : 0 < M) (hx : |x| ≤ 2 * M) :
    1 ≤ max M |x| / M ∧ max M |x| / M ≤ 2 ∧ (max M |x| / M = 2 ↔ |x| = 2 * M) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [le_div_iff₀ hM]; simpa using le_max_left M |x|
  · rw [div_le_iff₀ hM]; exact max_le (by linarith) hx
  · rw [div_eq_iff hM.ne']
    constructor
    · intro h
      rcases le_total M |x| with h1 | h1
      · rw [max_eq_right h1] at h; linarith
      · rw [max_eq_left h1] at h; linarith
    · intro h
      rw [h, max_eq_right (by linarith)]

/-- Schur complement bound when the pivot has the larger absolute value. -/
lemma schur_le (a b c d M : ℝ) (hca : |c| ≤ |a|) (hb : |b| ≤ M) (hd : |d| ≤ M) :
    |d - c / a * b| ≤ 2 * M := by
  have hr : |c / a| ≤ 1 := by
    rcases eq_or_ne a 0 with h | h
    · simp [h]
    · rw [abs_div]; exact div_le_one_of_le₀ hca (abs_nonneg a)
  have h1 : |c / a * b| ≤ M := by
    rw [abs_mul]
    calc |c / a| * |b| ≤ 1 * |b| := mul_le_mul_of_nonneg_right hr (abs_nonneg b)
      _ ≤ M := by linarith
  calc |d - c / a * b| ≤ |d| + |c / a * b| := abs_sub _ _
    _ ≤ 2 * M := by linarith

/-- Strict bound when the rows are swapped. -/
lemma schur_lt (a b c d M : ℝ) (hM : 0 < M) (hca : |a| < |c|) (hb : |b| ≤ M) (hd : |d| ≤ M) :
    |b - a / c * d| < 2 * M := by
  have hc : c ≠ 0 := by
    intro h; rw [h, abs_zero] at hca; linarith [abs_nonneg a]
  have hr : |a / c| < 1 := by
    rw [abs_div]; exact (div_lt_one (abs_pos.mpr hc)).mpr hca
  have h1 : |a / c * d| < M := by
    rw [abs_mul]
    rcases eq_or_lt_of_le (abs_nonneg d) with h | h
    · rw [← h, mul_zero]; exact hM
    · calc |a / c| * |d| < 1 * |d| := mul_lt_mul_of_pos_right hr h
        _ ≤ M := by linarith
  calc |b - a / c * d| ≤ |b| + |a / c * d| := abs_sub _ _
    _ < 2 * M := by linarith

/-- The equality case of `schur_le`. -/
lemma schur_eq (a b c d M : ℝ) (hM : 0 < M) (hca : |c| ≤ |a|) (hb : |b| ≤ M) (hd : |d| ≤ M) :
    |d - c / a * b| = 2 * M ↔ a ≠ 0 ∧ |c| = |a| ∧ |b| = M ∧ |d| = M ∧ a * d + b * c = 0 := by
  constructor
  · intro h
    have ha : a ≠ 0 := by
      intro ha
      have hc : c = 0 := by
        rw [ha, abs_zero] at hca; exact abs_nonpos_iff.mp hca
      rw [hc, zero_div, zero_mul, sub_zero] at h
      linarith
    have hr : |c / a| ≤ 1 := by
      rw [abs_div]; exact div_le_one_of_le₀ hca (abs_nonneg a)
    have hrb : |c / a * b| ≤ |b| := by
      rw [abs_mul]
      calc |c / a| * |b| ≤ 1 * |b| := mul_le_mul_of_nonneg_right hr (abs_nonneg b)
        _ = |b| := one_mul _
    have htri : |d - c / a * b| ≤ |d| + |c / a * b| := abs_sub _ _
    have hdM : |d| = M := by linarith
    have hbM : |b| = M := by linarith
    have hrbM : |c / a * b| = M := by linarith
    have hr1 : |c / a| = 1 := by
      rw [abs_mul, hbM] at hrbM
      field_simp at hrbM
      linarith
    have hca' : |c| = |a| := by
      rw [abs_div, div_eq_one_iff_eq (abs_ne_zero.mpr ha)] at hr1
      exact hr1
    refine ⟨ha, hca', hbM, hdM, ?_⟩
    -- d = - (c / a) * b
    have key : d = -(c / a * b) := by
      rcases abs_cases d with ⟨hd1, _⟩ | ⟨hd1, _⟩ <;>
        rcases abs_cases (c / a * b) with ⟨hx1, _⟩ | ⟨hx1, _⟩ <;>
        rcases abs_cases (d - c / a * b) with ⟨hy1, _⟩ | ⟨hy1, _⟩ <;>
        linarith
    rw [key]
    field_simp
    ring
  · rintro ⟨ha, hca', hbM, hdM, hsum⟩
    have hd' : d = -(b * c) / a := by
      field_simp; linarith
    have : d - c / a * b = -2 * (b * c / a) := by
      rw [hd']; ring
    rw [this, abs_mul, abs_div, abs_mul, hca', hbM]
    rw [show |(-2 : ℝ)| = 2 by norm_num]
    field_simp [abs_ne_zero.mpr ha]

lemma part12 (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : A ≠ 0) :
    (1 ≤ growth2 A ∧ growth2 A ≤ 2) ∧
      (growth2 A = 2 ↔ A 0 0 ≠ 0 ∧ |A 1 0| = |A 0 0| ∧ |A 0 1| = maxEntry A ∧
        |A 1 1| = maxEntry A ∧ A 0 0 * A 1 1 + A 0 1 * A 1 0 = 0) := by
  have hM := maxEntry_pos A hA
  obtain ⟨h1, h2, h3, h4⟩ := entry_le A
  unfold growth2
  split_ifs with hp
  · have hx := schur_le (A 0 0) (A 0 1) (A 1 0) (A 1 1) (maxEntry A) hp h2 h4
    obtain ⟨r1, r2, r3⟩ := ratio_bounds _ _ hM hx
    refine ⟨⟨r1, r2⟩, ?_⟩
    rw [r3, schur_eq _ _ _ _ _ hM hp h2 h4]
  · push_neg at hp
    have hx := schur_lt (A 0 0) (A 0 1) (A 1 0) (A 1 1) (maxEntry A) hM hp h2 h4
    obtain ⟨r1, r2, r3⟩ := ratio_bounds _ _ hM hx.le
    refine ⟨⟨r1, r2⟩, ?_⟩
    rw [r3]
    constructor
    · intro h; linarith
    · rintro ⟨_, h, _⟩; linarith

lemma sign_growth (f : Fin 2 → Fin 2 → Bool) :
    growth2 (signMat f) = if (f 0 0 == f 1 1) = (f 0 1 == f 1 0) then 1 else 2 := by
  unfold growth2 maxEntry signMat
  cases h00 : f 0 0 <;> cases h01 : f 0 1 <;> cases h10 : f 1 0 <;> cases h11 : f 1 1 <;>
    simp [h00, h01, h10, h11] <;> norm_num

end GrowthTwo

open GrowthTwo in
theorem OMA.solution : type_of% @OMA.S_mo_127761_c2.main := by
  refine ⟨fun A hA => (part12 A hA).1, fun A hA => (part12 A hA).2, ?_, ?_, ?_⟩
  · intro f
    rw [sign_growth]
    split_ifs <;> simp
  · have : (Finset.univ.filter (fun f : Fin 2 → Fin 2 → Bool =>
        OMA.S_mo_127761_c2.growth2 (OMA.S_mo_127761_c2.signMat f) = 2)) =
        Finset.univ.filter (fun f : Fin 2 → Fin 2 → Bool =>
          ¬ ((f 0 0 == f 1 1) = (f 0 1 == f 1 0))) := by
      apply Finset.filter_congr
      intro f _
      rw [sign_growth]
      split_ifs <;> simp_all
    rw [this]
    decide
  · have : (Finset.univ.filter (fun f : Fin 2 → Fin 2 → Bool =>
        OMA.S_mo_127761_c2.growth2 (OMA.S_mo_127761_c2.signMat f) = 1)) =
        Finset.univ.filter (fun f : Fin 2 → Fin 2 → Bool =>
          ((f 0 0 == f 1 1) = (f 0 1 == f 1 0))) := by
      apply Finset.filter_congr
      intro f _
      rw [sign_growth]
      split_ifs <;> simp_all
    rw [this]
    decide
