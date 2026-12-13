import OMAStatements.S_mo_239311
import Mathlib.Tactic

open OMA.S_mo_239311

theorem OMA.solution : type_of% @OMA.S_mo_239311.main := by
  intro a b ha hab
  have hb : 0 < b := ha.trans hab
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z w h
    have h2 := congrArg Prod.snd h
    simp only [discMap] at h2
    exact mul_left_cancel₀ (by exact_mod_cast hb.ne') h2
  · intro z hz
    simp only [discMap, norm_mul, Complex.norm_real, Complex.norm_conj, hz, mul_one,
      Real.norm_eq_abs]
    exact ⟨abs_of_pos ha, abs_of_pos hb⟩
  · intro u v
    simp only [omegaStd, omegaC, discMap, map_mul, Complex.conj_ofReal, Complex.conj_conj,
      Complex.mul_im, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
      Complex.ofReal_im]
    ring
  · nlinarith [mul_pos (sub_pos.2 hab) (add_pos ha hb)]
