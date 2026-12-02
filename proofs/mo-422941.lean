import OMAStatements.S_mo_422941
import Mathlib

namespace OMA.W220

theorem mk2 (x y z t x' y' z' t' : ℂ) (h1 : x = x') (h2 : y = y') (h3 : z = z') (h4 : t = t') :
    (!![x, y; z, t] : Matrix (Fin 2) (Fin 2) ℂ) = !![x', y'; z', t'] := by
  subst h1 h2 h3 h4
  rfl

noncomputable def gA : Matrix.SpecialLinearGroup (Fin 2) ℂ :=
  ⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two]⟩

noncomputable def gB (w : ℂ) : Matrix.SpecialLinearGroup (Fin 2) ℂ :=
  ⟨!![1, 0; -w, 1], by simp [Matrix.det_fin_two]⟩

theorem hA : gA.1 = !![1, 1; 0, 1] := rfl
theorem hB (w : ℂ) : (gB w).1 = !![1, 0; -w, 1] := rfl
theorem hAi : (gA⁻¹).1 = !![1, -1; 0, 1] := by
  rw [Matrix.SpecialLinearGroup.coe_inv, hA, Matrix.adjugate_fin_two_of]
  simp
theorem hBi (w : ℂ) : ((gB w)⁻¹).1 = !![1, 0; w, 1] := by
  rw [Matrix.SpecialLinearGroup.coe_inv, hB, Matrix.adjugate_fin_two_of]
  simp

noncomputable def ga (w : ℂ) : Matrix.SpecialLinearGroup (Fin 2) ℂ :=
  gA * (gB w)⁻¹ * gA * gB w * gB w

noncomputable def gb (w : ℂ) : Matrix.SpecialLinearGroup (Fin 2) ℂ :=
  gA⁻¹ * gA⁻¹ * gB w * gA * (gB w)⁻¹ * (gB w)⁻¹ * gA * (gB w)⁻¹ * gA * gA

theorem ha (w : ℂ) (hw : w ^ 2 + w + 1 = 0) :
    (ga w).1 = !![3 - w, w + 2; w + 2, w + 1] := by
  simp only [ga, Matrix.SpecialLinearGroup.coe_mul, hA, hB, hAi, hBi, Matrix.mul_fin_two]
  refine mk2 _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
  · linear_combination (-2 : ℂ) * hw
  · linear_combination (0 : ℂ) * hw
  · linear_combination (-2 : ℂ) * hw
  · linear_combination (0 : ℂ) * hw

theorem hb (w : ℂ) (hw : w ^ 2 + w + 1 = 0) :
    (gb w).1 = !![-6 * w - 1, -14 * w - 6; 4 * w, 10 * w + 3] := by
  simp only [gb, Matrix.SpecialLinearGroup.coe_mul, hA, hB, hAi, hBi, Matrix.mul_fin_two]
  refine mk2 _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
  · linear_combination (4 * w + 2) * hw
  · linear_combination (8 * w + 8) * hw
  · linear_combination (-2 * w) * hw
  · linear_combination (-4 * w - 2) * hw

theorem memA (w : ℂ) : gA ∈ OMA.S_mo_422941.groupLift w :=
  Subgroup.subset_closure (Or.inl rfl)

theorem memB (w : ℂ) : gB w ∈ OMA.S_mo_422941.groupLift w :=
  Subgroup.subset_closure (Or.inr rfl)

end OMA.W220

open OMA.W220 in
theorem OMA.solution : type_of% @OMA.S_mo_422941.main := by
  intro w hw3 hw1
  have hw : w ^ 2 + w + 1 = 0 := by
    have h : (w - 1) * (w ^ 2 + w + 1) = 0 := by linear_combination hw3
    rcases mul_eq_zero.mp h with h | h
    · exact absurd (sub_eq_zero.mp h) hw1
    · exact h
  have mA := memA w
  have mB := memB w
  have mAi := Subgroup.inv_mem _ mA
  have mBi := Subgroup.inv_mem _ mB
  have hs : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    have : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    exact_mod_cast this
  have hsr : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hspos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have a00 : (ga w).1 0 0 = 3 - w := by rw [ha w hw]; rfl
  have a01 : (ga w).1 0 1 = w + 2 := by rw [ha w hw]; rfl
  have a10 : (ga w).1 1 0 = w + 2 := by rw [ha w hw]; rfl
  have a11 : (ga w).1 1 1 = w + 1 := by rw [ha w hw]; rfl
  have b00 : (gb w).1 0 0 = -6 * w - 1 := by rw [hb w hw]; rfl
  have b01 : (gb w).1 0 1 = -14 * w - 6 := by rw [hb w hw]; rfl
  have b10 : (gb w).1 1 0 = 4 * w := by rw [hb w hw]; rfl
  have b11 : (gb w).1 1 1 = 10 * w + 3 := by rw [hb w hw]; rfl
  refine ⟨ga w, ?_, gb w, ?_, ?_, ?_, ?_⟩
  · exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ mA mBi)
      mA) mB) mB
  · exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _
      (Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _
      (Subgroup.mul_mem _ mAi mAi) mB) mA) mBi) mBi) mA) mBi) mA) mA
  · refine ⟨16, by norm_num, ?_⟩
    rw [Matrix.trace_fin_two, a00, a11]
    push_cast
    ring
  · rintro ⟨r, hr0, hr⟩
    rw [Matrix.trace_fin_two, b00, b11] at hr
    have h12 : (r : ℂ) = ((-12 : ℝ) : ℂ) := by
      push_cast
      linear_combination (-1 : ℂ) * hr + 16 * hw
    have : r = -12 := by exact_mod_cast h12
    linarith
  · refine ⟨-w, (1 - w) / 3,
      {q | 0 < q.2 ∧ (q.1 - Real.sqrt 3) * (q.1 - (-Real.sqrt 3)) + q.2 ^ 2 = 0},
      {q | 0 < q.2 ∧ (q.1 - (-9 / 2 + Real.sqrt 3 / 2)) * (q.1 - (-9 / 2 - Real.sqrt 3 / 2))
        + q.2 ^ 2 = 0}, ?_, ?_, ?_, ?_⟩
    · intro h0
      have h1 : w = 1 := by linear_combination (-3 : ℂ) * h0
      exact hw1 h1
    · left
      refine ⟨Real.sqrt 3, -Real.sqrt 3, by linarith, ?_, ?_, rfl⟩
      · unfold OMA.S_mo_422941.fixesFinite
        rw [a00, a01, a10, a11]
        set s : ℂ := ((Real.sqrt 3 : ℝ) : ℂ) with hsdef
        linear_combination (-s^2*w/9 + s^2/9 - 2*s*w/3 + 2*s/3 - w + 1) * hw + (w/3 - 1/3) * hs
      · unfold OMA.S_mo_422941.fixesFinite
        rw [a00, a01, a10, a11]
        push_cast
        set s : ℂ := ((Real.sqrt 3 : ℝ) : ℂ) with hsdef
        linear_combination (-s^2*w/9 + s^2/9 + 2*s*w/3 - 2*s/3 - w + 1) * hw + (w/3 - 1/3) * hs
    · left
      refine ⟨-9 / 2 + Real.sqrt 3 / 2, -9 / 2 - Real.sqrt 3 / 2, by linarith, ?_, ?_, rfl⟩
      · unfold OMA.S_mo_422941.fixesFinite
        rw [b00, b01, b10, b11]
        push_cast
        set s : ℂ := ((Real.sqrt 3 : ℝ) : ℂ) with hsdef
        linear_combination (-s^2*w/9 + s^2/3 + 2*s*w/3 - 2*s/3 - w - 1) * hw + (-w/3 - 1/3) * hs
      · unfold OMA.S_mo_422941.fixesFinite
        rw [b00, b01, b10, b11]
        push_cast
        set s : ℂ := ((Real.sqrt 3 : ℝ) : ℂ) with hsdef
        linear_combination (-s^2*w/9 + s^2/3 - 2*s*w/3 + 2*s/3 - w - 1) * hw + (-w/3 - 1/3) * hs
    · rw [Set.disjoint_left]
      rintro ⟨x, h⟩ ⟨h1, h2⟩ ⟨h3, h4⟩
      simp only at h1 h2 h3 h4
      nlinarith [sq_nonneg (x + 5 / 2), sq_nonneg h]
