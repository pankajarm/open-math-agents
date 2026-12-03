import OMAStatements.S_mo_449985
import Mathlib

theorem OMA.S288b.pos (x : ℝ) : 0 < 1 + Real.exp (-x) := by positivity

theorem OMA.S288b.cdh : ContDiff ℝ ⊤ OMA.S_mo_449985.h := by
  unfold OMA.S_mo_449985.h
  apply ContDiff.div
  · exact Real.contDiff_exp.comp contDiff_neg
  · exact (contDiff_const.add (Real.contDiff_exp.comp contDiff_neg)).pow 4
  · intro x; exact (pow_pos (OMA.S288b.pos x) 4).ne'

theorem OMA.S288b.cdf : ContDiff ℝ ⊤ OMA.S_mo_449985.f := by
  unfold OMA.S_mo_449985.f
  apply ContDiff.div
  · exact contDiff_const
  · exact (contDiff_const.add (Real.contDiff_exp.comp contDiff_neg))
  · intro x; exact (OMA.S288b.pos x).ne'

theorem OMA.S288b.der (x : ℝ) : HasDerivAt OMA.S_mo_449985.f
    (Real.exp (-x) / (1 + Real.exp (-x)) ^ 2) x := by
  unfold OMA.S_mo_449985.f
  have h1 : HasDerivAt (fun x : ℝ => 1 + Real.exp (-x)) (-Real.exp (-x)) x := by
    have := ((hasDerivAt_neg x).exp).const_add 1
    exact this.congr_deriv (by ring)
  have h2 := (hasDerivAt_const x (1 : ℝ)).div h1 (OMA.S288b.pos x).ne'
  have h3 : HasDerivAt (fun y : ℝ => 1 / (1 + Real.exp (-y)))
      ((0 * (1 + Real.exp (-x)) - 1 * -Real.exp (-x)) / (1 + Real.exp (-x)) ^ 2) x := h2
  exact h3.congr_deriv (by ring)

theorem OMA.solution : type_of% @OMA.S_mo_449985.main := by
  refine ⟨fun x => ?_, OMA.S288b.cdh, OMA.S288b.cdf, ⟨0, 1, ?_⟩, OMA.S288b.der, fun x => ?_⟩
  · unfold OMA.S_mo_449985.h
    exact div_pos (Real.exp_pos _) (pow_pos (OMA.S288b.pos x) 4)
  · unfold OMA.S_mo_449985.f
    intro h
    have hp0 := OMA.S288b.pos 0
    have hp1 := OMA.S288b.pos 1
    rw [div_eq_div_iff hp0.ne' hp1.ne'] at h
    have : Real.exp (-1) < Real.exp (-0) := Real.exp_lt_exp.mpr (by norm_num)
    linarith
  · rw [(OMA.S288b.der x).deriv]
    unfold OMA.S_mo_449985.h OMA.S_mo_449985.f
    have hp := OMA.S288b.pos x
    have he := Real.exp_pos (-x)
    field_simp
