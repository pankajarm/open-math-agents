import OMAStatements.S_mo_492293
import Mathlib

namespace OMA_H_S
open Metric OMA.S_mo_492293

theorem unit (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (v : E) (hv : v ≠ 0) :
    ‖((‖v‖⁻¹ : ℝ) : ℂ) • v‖ = 1 := by
  have h : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
  rw [norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ h]

theorem kob_eq (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (v : E) : kob v = ‖v‖ := by
  unfold kob
  refine IsLeast.csInf_eq ⟨?_, ?_⟩
  · by_cases hv : v = 0
    · refine ⟨0, fun _ => 0, by simp [hv], rfl, differentiableOn_const _, ?_, by simp [hv]⟩
      intro z _
      simp
    · set u : E := ((‖v‖⁻¹ : ℝ) : ℂ) • v with hu
      have h1 : ‖u‖ = 1 := unit E v hv
      have h : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
      refine ⟨(‖v‖ : ℂ), fun z => z • u, by simp, by simp, ?_, ?_, ?_⟩
      · exact (differentiable_id.smul_const u).differentiableOn
      · intro z hz
        simpa [norm_smul, h1] using hz
      · have hd : HasDerivAt (fun z : ℂ => z • u) ((1 : ℂ) • u) 0 :=
          (hasDerivAt_id (0 : ℂ)).smul_const u
        rw [hd.deriv, one_smul, hu, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ h,
          Complex.ofReal_one, one_smul]
  · rintro r ⟨c, f, rfl, h0, hd, hm, rfl⟩
    have := Complex.norm_deriv_le_div_of_mapsTo_ball (f := f) (c := 0) (R₁ := 1) (R₂ := 1) hd
      (by rw [h0]; exact hm.mono_right ball_subset_closedBall) one_pos
    rw [norm_smul]
    calc ‖c‖ * ‖deriv f 0‖ ≤ ‖c‖ * 1 := by
          apply mul_le_mul_of_nonneg_left (by simpa using this) (norm_nonneg _)
      _ = ‖c‖ := mul_one _

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_492293.main := by
  refine ⟨fun E _ _ v => OMA_H_S.kob_eq E v, ?_⟩
  intro E F _ _ _ _ _ _ ⟨B, hB⟩
  obtain ⟨x0, hx0⟩ := exists_ne (0 : E)
  obtain ⟨y0, hy0⟩ := exists_ne (0 : F)
  obtain ⟨x, hx⟩ : ∃ x : E, ‖x‖ = 1 := ⟨_, OMA_H_S.unit E x0 hx0⟩
  obtain ⟨y, hy⟩ : ∃ y : F, ‖y‖ = 1 := ⟨_, OMA_H_S.unit F y0 hy0⟩
  have key : ∀ a b : E × F, B (a + b) (a + b) + B (a - b) (a - b) = 2 * B a a + 2 * B b b := by
    intro a b
    simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply]
    ring
  have h := key (x, 0) (0, y)
  simp only [hB, OMA_H_S.kob_eq, Prod.mk_add_mk, Prod.mk_sub_mk, add_zero, zero_add, sub_zero,
    zero_sub, Prod.norm_def, norm_neg, norm_zero, hx, hy] at h
  norm_num at h
