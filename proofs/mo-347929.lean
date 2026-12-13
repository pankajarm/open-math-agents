import OMAStatements.S_mo_347929
import Mathlib
-- Credit: @pankajarm

theorem bilip_one_le_x2 {X Y : Type} [MetricSpace X] [MetricSpace Y] [Nontrivial X]
    (f : X ≃ Y) (Kf Kfi : NNReal) (hf : LipschitzWith Kf f) (hfi : LipschitzWith Kfi f.symm) :
    1 ≤ (Kf : ℝ) * (Kfi : ℝ) := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  have hd : 0 < dist x y := dist_pos.2 hxy
  have h1 := hfi.dist_le_mul (f x) (f y)
  have h2 := hf.dist_le_mul x y
  simp only [Equiv.symm_apply_apply] at h1
  have h3 : dist x y ≤ (Kf * Kfi : ℝ) * dist x y := by
    calc dist x y ≤ Kfi * dist (f x) (f y) := h1
      _ ≤ Kfi * (Kf * dist x y) := mul_le_mul_of_nonneg_left h2 (NNReal.coe_nonneg _)
      _ = (Kf * Kfi : ℝ) * dist x y := by ring
  by_contra hc
  push Not at hc
  have := mul_lt_mul_of_pos_right hc hd
  linarith

theorem one_le_max_x2 (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : 1 ≤ a * b) : 1 ≤ max a b := by
  by_contra hc
  push Not at hc
  have h1 : a < 1 := lt_of_le_of_lt (le_max_left _ _) hc
  have h2 : b < 1 := lt_of_le_of_lt (le_max_right _ _) hc
  nlinarith

theorem OMA.solution : type_of% @OMA.S_mo_347929.main := by
  intro X Y Z _ _ _ _ f g Kf Kfi Kg Kgi hf hfi hg hgi
  have _ : Nontrivial Y := f.symm.nontrivial
  have A := bilip_one_le_x2 f Kf Kfi hf hfi
  have B := bilip_one_le_x2 g Kg Kgi hg hgi
  have a0 := NNReal.coe_nonneg Kf
  have a1 := NNReal.coe_nonneg Kfi
  have a2 := NNReal.coe_nonneg Kg
  have a3 := NNReal.coe_nonneg Kgi
  have Mf := one_le_max_x2 _ _ a0 a1 A
  have Mg := one_le_max_x2 _ _ a2 a3 B
  refine ⟨A, Real.log_nonneg Mf, hg.comp hf, hfi.comp hgi, ?_⟩
  rw [← Real.log_mul (by positivity) (by positivity)]
  push_cast
  have p1 : (Kg : ℝ) * Kf ≤ max (Kf : ℝ) Kfi * max (Kg : ℝ) Kgi := by
    rw [mul_comm]
    exact mul_le_mul (le_max_left _ _) (le_max_left _ _) a2 (by positivity)
  have p2 : (Kfi : ℝ) * Kgi ≤ max (Kf : ℝ) Kfi * max (Kg : ℝ) Kgi :=
    mul_le_mul (le_max_right _ _) (le_max_right _ _) a3 (by positivity)
  have pos : 0 < max ((Kg : ℝ) * Kf) ((Kfi : ℝ) * Kgi) := by
    have : 0 < (Kg : ℝ) * Kf ∨ 0 < (Kfi : ℝ) * Kgi := by
      by_contra hc
      push Not at hc
      have e1 : (Kg : ℝ) * Kf = 0 := le_antisymm hc.1 (by positivity)
      have : ((Kg : ℝ) * Kf) * ((Kfi : ℝ) * Kgi) = ((Kf : ℝ) * Kfi) * ((Kg : ℝ) * Kgi) := by ring
      rw [e1, zero_mul] at this
      nlinarith
    rcases this with h | h
    · exact lt_of_lt_of_le h (le_max_left _ _)
    · exact lt_of_lt_of_le h (le_max_right _ _)
  exact Real.log_le_log pos (max_le p1 p2)
