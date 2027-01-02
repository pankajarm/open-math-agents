import OMAStatements.S_mo_385774_c2
import Mathlib

namespace P3a
open UpperHalfPlane MatrixGroups OMA.S_mo_385774_c2

theorem flat_coe (p : Set.Ioi (0 : ℝ) × ℝ) :
    (flatRatio p : ℂ) = ⟨p.2 / p.1, 1 / p.1 / p.1⟩ := by
  apply Complex.ext <;> simp [flatRatio, Complex.div_ofReal_re, Complex.div_ofReal_im]

theorem flat_bij : Function.Bijective flatRatio := by
  constructor
  · rintro ⟨⟨l, hl⟩, t⟩ ⟨⟨m, hm⟩, s⟩ h
    have h' := congrArg (fun z : ℍ => (z : ℂ)) h
    simp only [flat_coe] at h'
    have h1 := congrArg Complex.re h'
    have h2 := congrArg Complex.im h'
    simp only at h1 h2
    have hl' : (0 : ℝ) < l := hl
    have hm' : (0 : ℝ) < m := hm
    have e : l = m := by
      field_simp at h2
      nlinarith
    subst e
    have : t = s := by field_simp at h1; exact h1
    subst this; rfl
  · intro z
    have hz : 0 < z.im := z.im_pos
    have hs : 0 < Real.sqrt z.im := Real.sqrt_pos.2 hz
    refine ⟨(⟨1 / Real.sqrt z.im, by simp [hz]⟩, z.re / Real.sqrt z.im), ?_⟩
    apply UpperHalfPlane.ext
    rw [flat_coe]
    have e := Real.mul_self_sqrt hz.le
    apply Complex.ext
    · simp; field_simp
    · simp; exact e

theorem flat_twist (l : Set.Ioi (0 : ℝ)) (t : ℝ) :
    (flatRatio (l, t + l) : ℂ) = flatRatio (l, t) + 1 := by
  have hl : (l : ℝ) ≠ 0 := ne_of_gt l.2
  rw [flat_coe, flat_coe]
  apply Complex.ext
  · simp; field_simp
  · simp

theorem guess_bad (g : SL(2, ℤ)) :
    g • guess 1 1 one_pos one_pos ≠ guess 1 (1 + 1) one_pos (by norm_num) := by
  intro h
  have hd := g.det_coe
  rw [Matrix.det_fin_two] at hd
  have h' := congrArg (fun z : ℍ => (z : ℂ)) h
  simp only [UpperHalfPlane.specialLinearGroup_apply] at h'
  have hw : ((algebraMap ℤ ℝ (g 1 0) : ℝ) : ℂ) * (guess 1 1 one_pos one_pos : ℂ)
      + ((algebraMap ℤ ℝ (g 1 1) : ℝ) : ℂ) ≠ 0 := by
    intro h0
    rw [h0, div_zero] at h'
    have := congrArg Complex.re h'
    norm_num [guess] at this
  rw [div_eq_iff hw] at h'
  have h1 := congrArg Complex.re h'
  have h2 := congrArg Complex.im h'
  generalize g 0 0 = a at *
  generalize g 0 1 = b at *
  generalize g 1 0 = c at *
  generalize g 1 1 = d at *
  simp [guess] at h1 h2
  have e1 : 2 * (a + b) = 3 * c + 4 * d := by
    have : (2 * (a + b) : ℝ) = 3 * c + 4 * d := by linarith
    exact_mod_cast this
  have e2 : 2 * a = 5 * c + d := by
    have : (2 * a : ℝ) = 5 * c + d := by linarith
    exact_mod_cast this
  have e3 : c * c + (c + d) * (c + d) = 2 := by
    have hb : 2 * b = 3 * d - 2 * c := by linarith
    linear_combination 2 * hd - d * e2 + c * hb
  have hc : c ≤ 1 := by nlinarith [mul_self_nonneg (c + d)]
  have hc' : -1 ≤ c := by nlinarith [mul_self_nonneg (c + d)]
  have hd1 : c + d ≤ 1 := by nlinarith [mul_self_nonneg c]
  have hd2 : -1 ≤ c + d := by nlinarith [mul_self_nonneg c]
  have hc2 : c = -1 ∨ c = 0 ∨ c = 1 := by omega
  rcases hc2 with rfl | rfl | rfl <;>
  · have hdd : d = -2 ∨ d = -1 ∨ d = 0 ∨ d = 1 ∨ d = 2 := by omega
    rcases hdd with rfl | rfl | rfl | rfl | rfl <;> omega

end P3a

theorem OMA.solution : type_of% @OMA.S_mo_385774_c2.main := by
  refine ⟨fun ⟨g, hg⟩ => P3a.guess_bad g hg, P3a.flat_bij, fun l t => ⟨?_, P3a.flat_twist l t⟩⟩
  apply UpperHalfPlane.ext
  rw [P3a.flat_twist, UpperHalfPlane.modular_T_smul]
  simp [add_comm]
