import OMAStatements.S_mo_356279
import Mathlib

namespace OMA.W245b
open OMA.S_mo_356279

noncomputable def uu (k : ℕ) : ℝ := 3 / 4 + 1 / (8 * ((k : ℝ) + 1))

noncomputable def tt (k : ℕ) : ℝ := 3 * uu k ^ 2 / (12 * uu k - 4)

lemma uu_gt (k : ℕ) : 3 / 4 < uu k := by
  unfold uu; have : (0 : ℝ) < 8 * ((k : ℝ) + 1) := by positivity
  have := one_div_pos.mpr this; linarith

lemma uu_le (k : ℕ) : uu k ≤ 7 / 8 := by
  unfold uu
  have h1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) k; linarith
  have : 1 / (8 * ((k : ℝ) + 1)) ≤ 1 / 8 := by
    apply one_div_le_one_div_of_le (by norm_num); linarith
  linarith

lemma uu_inj : Function.Injective uu := by
  intro a b h
  unfold uu at h
  have ha : (0 : ℝ) < 8 * ((a : ℝ) + 1) := by positivity
  have hb : (0 : ℝ) < 8 * ((b : ℝ) + 1) := by positivity
  have : 1 / (8 * ((a : ℝ) + 1)) = 1 / (8 * ((b : ℝ) + 1)) := by linarith
  rw [div_eq_div_iff ha.ne' hb.ne'] at this
  exact_mod_cast (by linarith : (a : ℝ) = b)

lemma tt_inj : Function.Injective tt := by
  intro a b h
  apply uu_inj
  unfold tt at h
  have h1 := uu_gt a; have h2 := uu_gt b
  have ha : (0 : ℝ) < 12 * uu a - 4 := by linarith
  have hb : (0 : ℝ) < 12 * uu b - 4 := by linarith
  rw [div_eq_div_iff ha.ne' hb.ne'] at h
  have key : (uu a - uu b) * (3 * uu a * uu b - uu a - uu b) = 0 := by nlinarith
  rcases mul_eq_zero.mp key with h3 | h3
  · linarith
  · nlinarith

end OMA.W245b

open OMA.W245b in
theorem OMA.solution : type_of% @OMA.S_mo_356279.main := by
  refine ⟨(0, 0), (3, 0), (0, 4), ?_, ?_⟩
  · simp [OMA.S_mo_356279.area]
  · intro n
    refine ⟨fun i => tt i.val, ?_, ?_⟩
    · intro i j h; exact Fin.ext (tt_inj h)
    · intro i
      have h1 := uu_gt i.val
      have h2 := uu_le i.val
      have hd : (0 : ℝ) < 12 * uu i.val - 4 := by linarith
      refine ⟨?_, ?_, ?_⟩
      · unfold tt; positivity
      · unfold tt; rw [div_lt_one hd]; nlinarith
      · refine ⟨uu i.val, 3 * uu i.val / (12 * uu i.val - 4), by linarith, by linarith,
          by positivity, ?_, ?_⟩
        · rw [div_lt_one hd]; linarith
        · simp only [OMA.S_mo_356279.area, OMA.S_mo_356279.sideLength]
          have h5 : Real.sqrt ((3 : ℝ) ^ 2 + 4 ^ 2) = 5 := by
            rw [show (3 : ℝ) ^ 2 + 4 ^ 2 = 5 ^ 2 by norm_num]
            exact Real.sqrt_sq (by norm_num)
          have hv : 0 < 3 * uu i.val / (12 * uu i.val - 4) := by positivity
          have hu : 0 < uu i.val := by linarith
          simp
          rw [h5, abs_of_pos hu, abs_of_pos hv, Real.sqrt_sq (by positivity),
            Real.sqrt_sq (by positivity)]
          unfold tt
          constructor
          · field_simp
          · have hne : 12 * uu i.val - 4 ≠ 0 := hd.ne'
            have hinv : (12 * uu i.val - 4) * (12 * uu i.val - 4)⁻¹ = 1 := mul_inv_cancel₀ hne
            field_simp
            linear_combination -hinv
