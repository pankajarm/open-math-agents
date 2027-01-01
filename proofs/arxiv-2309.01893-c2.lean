import OMAStatements.S_arxiv_2309_01893_c2
import Mathlib

open Quaternion

namespace WG01B

def qi : Quaternion ℝ := ⟨0, 1, 0, 0⟩

theorem iI : qi * qi = -1 := by
  apply Quaternion.ext <;>
    simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
      Quaternion.re_neg, Quaternion.imI_neg, Quaternion.imJ_neg, Quaternion.imK_neg] <;> simp [qi]

noncomputable def F : ℂ →ₐ[ℝ] (Quaternion ℝ) := Complex.lift ⟨qi, iI⟩

theorem F_apply (z : ℂ) : F z = algebraMap ℝ (Quaternion ℝ) z.re + z.im • qi := by
  show Complex.liftAux qi iI z = _
  exact Complex.liftAux_apply qi iI z

theorem qsin_F (z : ℂ) : OMA.S_arxiv_2309_01893_c2.qsin (F z) = F (Complex.sin z) := by
  have hc : Continuous F := F.toLinearMap.continuous_of_finiteDimensional
  have h := (Complex.hasSum_sin z).map F.toLinearMap.toAddMonoidHom hc
  unfold OMA.S_arxiv_2309_01893_c2.qsin
  refine HasSum.tsum_eq ?_
  convert h using 1
  swap
  · rfl
  funext n
  simp only [Function.comp_apply]
  have e : (-1 : ℂ) ^ n * z ^ (2 * n + 1) / ((2 * n + 1).factorial : ℂ) =
      ((-1 : ℝ) ^ n / ((2 * n + 1).factorial : ℝ)) • z ^ (2 * n + 1) := by
    rw [Complex.real_smul]; push_cast; ring
  rw [e]
  change _ = F (((-1 : ℝ) ^ n / ((2 * n + 1).factorial : ℝ)) • z ^ (2 * n + 1))
  rw [map_smul, map_pow]

theorem F_ofReal (r : ℝ) : F (r : ℂ) = (r : (Quaternion ℝ)) := by
  rw [F_apply]; simp [Quaternion.algebraMap_def]

end WG01B

theorem OMA.solution : type_of% @OMA.S_arxiv_2309_01893_c2.main := by
  intro ω₁ ω₂ lam hl
  set d : ℝ := (ω₂ - ω₁) / lam with hd
  obtain ⟨z, hz⟩ := Complex.sin_surjective (d : ℂ)
  set c : ℝ := (ω₁ + ω₂) / 2
  have hs : OMA.S_arxiv_2309_01893_c2.qsin (WG01B.F z) = (d : (Quaternion ℝ)) := by
    rw [WG01B.qsin_F, hz, WG01B.F_ofReal]
  have hs' : OMA.S_arxiv_2309_01893_c2.qsin (-WG01B.F z) = -(d : (Quaternion ℝ)) := by
    rw [← map_neg, WG01B.qsin_F, Complex.sin_neg, hz, map_neg, WG01B.F_ofReal]
  refine ⟨fun t => (c * t) • (1 : (Quaternion ℝ)), fun t => (c * t) • (1 : (Quaternion ℝ)) + WG01B.F z,
    ?_, ?_, ?_, ?_⟩
  · intro t
    have h1 : HasDerivAt (fun t : ℝ => (c * t) • (1 : (Quaternion ℝ))) (c • (1 : (Quaternion ℝ))) t := by
      simpa using ((hasDerivAt_id t).const_mul c).smul_const (1 : (Quaternion ℝ))
    convert h1 using 1
    simp only [add_sub_cancel_left, hs]
    have key : c = ω₁ + lam / 2 * d := by simp only [c, hd]; field_simp; ring
    rw [key]
    apply Quaternion.ext <;> simp
  · intro t
    have h1 : HasDerivAt (fun t : ℝ => (c * t) • (1 : (Quaternion ℝ)) + WG01B.F z) (c • (1 : (Quaternion ℝ))) t := by
      simpa using (((hasDerivAt_id t).const_mul c).smul_const (1 : (Quaternion ℝ))).add_const (WG01B.F z)
    convert h1 using 1
    simp only [sub_add_cancel_left, hs']
    have key : c = ω₂ + lam / 2 * -d := by simp only [c, hd]; field_simp; ring
    rw [key]
    apply Quaternion.ext <;> simp
  · intro t; simp
  · intro hlt
    simp only [zero_smul, mul_zero, zero_add, sub_zero]
    intro h0
    rw [WG01B.F_apply] at h0
    simp at h0
    have hqi : WG01B.qi.imI = 1 := rfl
    rcases h0 with h0 | h0
    swap
    · rw [hqi] at h0; exact one_ne_zero h0
    have hzr : z = (z.re : ℂ) := by
      apply Complex.ext <;> simp [h0]
    rw [hzr, ← Complex.ofReal_sin] at hz
    have := Real.abs_sin_le_one z.re
    have hdr : Real.sin z.re = d := by exact_mod_cast hz
    rw [hdr, hd, abs_div, abs_of_pos hl, div_le_one hl] at this
    linarith
