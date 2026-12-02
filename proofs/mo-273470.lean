import OMAStatements.S_mo_273470
import Mathlib

open Metric

namespace OMA.W284A
open OMA.S_mo_273470

theorem schw {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {ψ : ℂ → E}
    (h : IsHolDisc ψ) (h0 : ψ 0 = 0) {t : ℂ} (ht : ‖t‖ < 1) : ‖ψ t‖ ≤ ‖t‖ :=
  Complex.norm_le_norm_of_mapsTo_ball h.1
    (fun z hz => mem_closedBall_zero_iff.2 (h.2 z hz).le) h0 ht

theorem back {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (p : E) (hp0 : p ≠ 0)
    (hp1 : ‖p‖ < 1) (φ ψ : ℂ → E) (hψ : DifferentiableOn ℂ ψ (ball (0 : ℂ) 1))
    (hb : ∀ z ∈ ball (0 : ℂ) 1, ‖ψ z‖ ≤ 1) (hv : ψ (‖p‖ : ℂ) = (‖p‖ : ℂ)⁻¹ • p)
    (hφ : ∀ z ∈ ball (0 : ℂ) 1, φ z = z • ψ z) : IsComplexGeodesic p φ ‖p‖ := by
  have hpn : (‖p‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hp0
  have hmem : (‖p‖ : ℂ) ∈ ball (0 : ℂ) 1 := by simpa using hp1
  refine ⟨⟨(differentiableOn_id.smul hψ).congr (fun z hz => hφ z hz), fun z hz => ?_⟩,
    norm_nonneg _, hp1, ?_, ?_, ?_⟩
  · rw [hφ z hz, norm_smul]
    have h1 := hb z hz
    have h2 : ‖z‖ < 1 := by simpa using hz
    nlinarith [norm_nonneg z, norm_nonneg (ψ z)]
  · rw [hφ 0 (mem_ball_self one_pos), zero_smul]
  · rw [hφ _ hmem, hv, smul_smul, mul_inv_cancel₀ hpn, one_smul]
  · intro ψ' t hd ht h0 hpt
    have := schw hd h0 ht
    rw [hpt] at this
    exact this

end OMA.W284A

open OMA.S_mo_273470 in
theorem OMA.solution : type_of% @OMA.S_mo_273470.main := by
  intro E _ _ _ p hp0 hp1
  have hpn : (‖p‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hp0
  have hmem : (‖p‖ : ℂ) ∈ ball (0 : ℂ) 1 := by simpa using hp1
  refine ⟨fun φ s => ⟨fun h => ?_, fun h => ?_⟩, fun hne => ?_⟩
  · obtain ⟨hd, hs0, hs1, h0, hs, hmin⟩ := h
    have e1 : ‖p‖ ≤ s := by
      have := OMA.W284A.schw hd h0 (t := (s : ℂ)) (by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs0]; exact hs1)
      rwa [hs, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs0] at this
    have e2 : s ≤ ‖p‖ := by
      have := hmin (fun z => z • ((‖p‖ : ℂ)⁻¹ • p)) (‖p‖ : ℂ) ⟨
        (differentiableOn_id.smul_const _), fun z hz => ?_⟩ (by simpa using hp1)
        (by simp) (by simp only [smul_smul, mul_inv_cancel₀ hpn, one_smul])
      · simpa using this
      · have hn : ‖(‖p‖ : ℂ)⁻¹ • p‖ = 1 := by
          rw [norm_smul, norm_inv, Complex.norm_real, norm_norm,
            inv_mul_cancel₀ (norm_ne_zero_iff.2 hp0)]
        rw [norm_smul, hn, mul_one]; simpa using hz
    have hseq : s = ‖p‖ := le_antisymm e2 e1
    subst hseq
    have hmaps : Set.MapsTo φ (ball (0 : ℂ) 1) (closedBall (φ 0) 1) := by
      rw [h0]; exact fun z hz => mem_closedBall_zero_iff.2 (hd.2 z hz).le
    refine ⟨rfl, dslope φ 0, (Complex.differentiableOn_dslope (ball_mem_nhds 0 one_pos)).2 hd.1,
      fun z hz => ?_, ?_, fun z hz => ?_⟩
    · simpa using Complex.norm_dslope_le_div_of_mapsTo_ball hd.1 hmaps hz
    · rw [dslope_of_ne _ hpn, slope_def_module, sub_zero, h0, sub_zero, hs]
    · have := sub_smul_dslope φ 0 z
      rw [sub_zero, h0, sub_zero] at this
      exact this.symm
  · obtain ⟨rfl, ψ, hψ, hb, hv, hφ⟩ := h
    exact OMA.W284A.back p hp0 hp1 φ ψ hψ hb hv hφ
  · set u : E := (‖p‖ : ℂ)⁻¹ • p with hu
    have hn : ‖u‖ = 1 := by
      rw [hu, norm_smul, norm_inv, Complex.norm_real, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 hp0)]
    unfold IsComplexExtreme at hne
    push Not at hne
    obtain ⟨v, hv, hv0⟩ := hne hn.le
    refine ⟨fun z => z • u, fun z => z • (u + ((z - (‖p‖ : ℂ)) / 2) • v),
      OMA.W284A.back p hp0 hp1 _ (fun _ => u) (differentiableOn_const _)
        (fun z _ => hn.le) rfl (fun z _ => rfl),
      OMA.W284A.back p hp0 hp1 _ (fun z => u + ((z - (‖p‖ : ℂ)) / 2) • v) ?_ ?_ ?_
        (fun z _ => rfl), (-1/2 : ℂ), by simp; norm_num, ?_⟩
    · exact (differentiableOn_const _).add
        ((((differentiableOn_id.sub_const _).div_const _)).smul_const _)
    · intro z hz
      apply hv
      have hz' : ‖z‖ < 1 := by simpa using hz
      rw [norm_div, Complex.norm_two]
      have := norm_sub_le z (‖p‖ : ℂ)
      rw [Complex.norm_real, norm_norm] at this
      rw [div_le_one (by norm_num)]
      linarith
    · simp only [sub_self, zero_div, zero_smul, add_zero]; exact hu
    · intro h
      have h2 := smul_right_injective E (show (-1/2 : ℂ) ≠ 0 by norm_num) h

      have h3 : ((-1/2 - (‖p‖ : ℂ)) / 2) • v = 0 := by
        have := congrArg (fun w => w - u) h2
        simpa using this.symm
      rcases smul_eq_zero.1 h3 with h4 | h4
      · have := congrArg Complex.re h4
        simp at this
        linarith [norm_nonneg p]
      · exact hv0 h4
