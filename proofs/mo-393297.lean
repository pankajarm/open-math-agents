import OMAStatements.S_mo_393297
import Mathlib

namespace OMA.P393297

noncomputable def φ (s : ℝ) : ℝ := expNegInvGlue s * expNegInvGlue (1 - s)

lemma φ_smooth : ContDiff ℝ (↑(⊤ : ℕ∞)) φ := by
  unfold φ
  exact expNegInvGlue.contDiff.mul (expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id))

lemma φ_cont : Continuous φ := φ_smooth.continuous

lemma φ_zero_left {s : ℝ} (h : s ≤ 0) : φ s = 0 := by
  simp [φ, expNegInvGlue.zero_of_nonpos h]

lemma φ_zero_right {s : ℝ} (h : 1 ≤ s) : φ s = 0 := by
  simp [φ, expNegInvGlue.zero_of_nonpos (show 1 - s ≤ 0 by linarith)]

lemma φ_pos {s : ℝ} (h0 : 0 < s) (h1 : s < 1) : 0 < φ s :=
  mul_pos (expNegInvGlue.pos_of_pos h0) (expNegInvGlue.pos_of_pos (by linarith))

lemma sq_ii (a b : ℝ) : IntervalIntegrable (fun s => φ s ^ 2) MeasureTheory.volume a b :=
  (φ_cont.pow 2).intervalIntegrable a b

lemma J_pos : 0 < ∫ s in (0:ℝ)..1, φ s ^ 2 :=
  intervalIntegral.intervalIntegral_pos_of_pos_on (sq_ii 0 1)
    (fun s hs => by have := φ_pos hs.1 hs.2; positivity) one_pos

lemma int04 : ∫ s in (0:ℝ)..4, φ s ^ 2 = ∫ s in (0:ℝ)..1, φ s ^ 2 := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (sq_ii 0 1) (sq_ii 1 4)]
  have : ∫ s in (1:ℝ)..4, φ s ^ 2 = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ))]
    · simp
    · intro s hs
      rw [Set.uIcc_of_le (by norm_num)] at hs
      simp [φ_zero_right hs.1]
  rw [this, add_zero]

lemma intm13 : ∫ s in (-1:ℝ)..3, φ s ^ 2 = ∫ s in (0:ℝ)..1, φ s ^ 2 := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (sq_ii (-1) 0) (sq_ii 0 3),
    ← intervalIntegral.integral_add_adjacent_intervals (sq_ii 0 1) (sq_ii 1 3)]
  have h1 : ∫ s in (1:ℝ)..3, φ s ^ 2 = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ))]
    · simp
    · intro s hs
      rw [Set.uIcc_of_le (by norm_num)] at hs
      simp [φ_zero_right hs.1]
  have h2 : ∫ s in (-1:ℝ)..0, φ s ^ 2 = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ))]
    · simp
    · intro s hs
      rw [Set.uIcc_of_le (by norm_num)] at hs
      simp [φ_zero_left hs.2]
  rw [h1, h2]; ring

end OMA.P393297

open OMA.P393297 MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_mo_393297.main := by
  refine ⟨fun t x => φ (t - x), fun t x => φ (t - (1 - x)) / 2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact φ_smooth.comp (contDiff_fst.sub contDiff_snd)
  · exact (φ_smooth.comp (contDiff_fst.sub (contDiff_const.sub contDiff_snd))).div_const 2
  · intro t _ x _
    rw [deriv_comp_sub_const (f := φ), deriv_comp_const_sub (f := φ)]
    ring
  · intro t _
    simp; ring
  · intro x hx
    exact φ_zero_left (by linarith [hx.1])
  · intro M hM
    set y : ℝ → ℝ → ℝ := fun t x => φ (t - x) with hy
    set v : ℝ → ℝ → ℝ := fun t x => φ (t - (1 - x)) / 2 with hv
    have hsp : OMA.S_mo_393297.spaceL2 v = (1/2 : ℝ) • OMA.S_mo_393297.spaceL2 y := by
      funext t
      simp only [OMA.S_mo_393297.spaceL2, Pi.smul_apply, smul_eq_mul, hv, hy]
      have : ∫ x in (0:ℝ)..1, (φ (t - (1 - x)) / 2) ^ 2
          = (1/4) * ∫ x in (0:ℝ)..1, (φ (t - x)) ^ 2 := by
        have e1 : ∫ x in (0:ℝ)..1, (φ (t - (1 - x)) / 2) ^ 2
            = ∫ x in (0:ℝ)..1, (1/4) * (φ (t - (1 - x))) ^ 2 := by
          congr 1; funext x; ring
        rw [e1, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_comp_sub_left (fun u => φ (t - u) ^ 2) (1:ℝ)]
        norm_num
      rw [this, Real.sqrt_mul (by norm_num)]
      congr 1
      rw [show (1/4:ℝ) = (1/2)^2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hA : OMA.S_mo_393297.timeLInfSpaceL2 v = (1/2) * OMA.S_mo_393297.timeLInfSpaceL2 y := by
      simp only [OMA.S_mo_393297.timeLInfSpaceL2]
      rw [hsp, eLpNormEssSup_const_smul, ENNReal.toReal_mul]
      congr 1
      simp
    have hAy : 0 ≤ OMA.S_mo_393297.timeLInfSpaceL2 y := ENNReal.toReal_nonneg
    have hBy : OMA.S_mo_393297.boundaryL2 y = Real.sqrt (∫ s in (0:ℝ)..1, φ s ^ 2) := by
      simp only [OMA.S_mo_393297.boundaryL2, hy]
      rw [intervalIntegral.integral_comp_sub_right (fun u => φ u ^ 2) (1:ℝ)]
      norm_num [intm13]
    have hBv : OMA.S_mo_393297.boundaryL2 v = (1/2) * Real.sqrt (∫ s in (0:ℝ)..1, φ s ^ 2) := by
      simp only [OMA.S_mo_393297.boundaryL2, hv]
      have e1 : ∫ t in (0:ℝ)..4, (φ (t - (1 - 1)) / 2) ^ 2
          = ∫ t in (0:ℝ)..4, (1/4) * φ t ^ 2 := by
        congr 1; funext t; ring_nf
      rw [e1, intervalIntegral.integral_const_mul, int04, Real.sqrt_mul (by norm_num)]
      congr 1
      rw [show (1/4:ℝ) = (1/2)^2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hJ : 0 < Real.sqrt (∫ s in (0:ℝ)..1, φ s ^ 2) := Real.sqrt_pos.mpr J_pos
    rw [hA, hBy, hBv]
    nlinarith [mul_pos hM hJ]

