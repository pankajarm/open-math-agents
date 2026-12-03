import OMAStatements.S_mo_250894
import Mathlib

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_250894.main := by
  rintro ⟨C, hC, h⟩
  let φb : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
  let φ : ℝ → ℝ := φb
  have hφc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ := φb.contDiff
  have hφs : HasCompactSupport φ := φb.hasCompactSupport
  have hφ0 : φ 0 = 1 := φb.one_of_mem_closedBall (by simp [φb])
  set A := ∫ x, φ x ^ 2 with hA
  set B := ∫ x, deriv φ x ^ 2 with hB
  have hApos : 0 < A := by
    have hc : Continuous (fun x => φ x ^ 2) := (hφc.continuous).pow 2
    refine hc.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 0) ?_ ?_ ?_
    · exact hφs.comp_left (g := fun y : ℝ => y ^ 2) (by simp)
    · intro x; positivity
    · simp [hφ0]
  have hBnn : 0 ≤ B := integral_nonneg (fun x => by positivity)
  set L : ℝ := max 1 ((C * B + 1) / A) with hL
  have hL1 : 1 ≤ L := le_max_left _ _
  have hLpos : 0 < L := by linarith
  have hLA : C * B + 1 ≤ L * A := by
    have : (C * B + 1) / A ≤ L := le_max_right _ _
    rwa [div_le_iff₀ hApos] at this
  let u : ℝ → ℝ := fun x => φ (L⁻¹ * x)
  have hu_c : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u := hφc.comp (contDiff_const.mul contDiff_id)
  have hu_s : HasCompactSupport u := by
    have := hφs.comp_homeomorph (Homeomorph.mulLeft₀ L⁻¹ (inv_ne_zero hLpos.ne'))
    exact this
  have hderiv : ∀ x, deriv u x = L⁻¹ * deriv φ (L⁻¹ * x) := by
    intro x
    exact deriv_comp_mul_left (f := φ) L⁻¹ x
  have hI1 : (∫ x, u x ^ 2) = L * A := by
    have := Measure.integral_comp_mul_left (fun y => φ y ^ 2) L⁻¹
    simp only [inv_inv, abs_of_pos hLpos, smul_eq_mul] at this
    exact this
  have hI2 : (∫ x, deriv u x ^ 2) = L⁻¹ * B := by
    simp_rw [hderiv, mul_pow]
    rw [integral_const_mul]
    have := Measure.integral_comp_mul_left (fun y => deriv φ y ^ 2) L⁻¹
    simp only [inv_inv, abs_of_pos hLpos, smul_eq_mul] at this
    rw [this, ← hB]
    field_simp
  have key := h u hu_c hu_s
  rw [hI1, hI2] at key
  have hLinv : 0 < L⁻¹ := inv_pos.mpr hLpos
  have h3 : L * A * L ≤ C * B - B := by
    have := mul_le_mul_of_nonneg_right key hLpos.le
    have e : (L * A + L⁻¹ * B) * L = L * A * L + B := by field_simp
    have e2 : C * (L⁻¹ * B) * L = C * B := by field_simp
    rw [e, e2] at this; linarith
  have : L * A ≤ L * A * L := le_mul_of_one_le_right (by positivity) hL1
  linarith

