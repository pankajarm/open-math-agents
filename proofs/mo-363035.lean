import OMAStatements.S_mo_363035
import Mathlib

namespace OMA.W243

noncomputable def ff (z : ℂ) : ℂ := Complex.exp (((z.re ^ 2 : ℝ) : ℂ) * Complex.I)

open scoped ContDiff in
theorem ff_contDiff : ContDiff ℝ ∞ ff := by
  unfold ff
  have h1 : ContDiff ℝ ∞ (fun z : ℂ => ((z.re ^ 2 : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp ((Complex.reCLM.contDiff).pow 2)
  exact Complex.contDiff_exp.comp (h1.mul contDiff_const)

theorem ff_norm (z : ℂ) : ‖ff z‖ = 1 := by
  unfold ff; exact Complex.norm_exp_ofReal_mul_I _

theorem ff_line (x : ℂ) : HasDerivAt (fun t : ℝ => ff (x + (t : ℂ)))
    (Complex.exp (((x.re ^ 2 : ℝ) : ℂ) * Complex.I) * (((2 * x.re : ℝ) : ℂ) * Complex.I)) 0 := by
  have h0 : HasDerivAt (fun t : ℝ => (x.re + t) ^ 2) (2 * x.re) 0 := by
    have := ((hasDerivAt_id (0:ℝ)).const_add x.re).fun_pow 2
    simpa using this
  have h1 := (h0.ofReal_comp).mul_const Complex.I
  have h2 := h1.cexp
  have e : (fun t : ℝ => ff (x + (t : ℂ))) =
      fun t : ℝ => Complex.exp ((((x.re + t) ^ 2 : ℝ) : ℂ) * Complex.I) := by
    funext t; simp [ff]
  rw [e]
  simpa using h2

end OMA.W243

open scoped ContDiff in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_363035.main) := by
  intro H
  let α : ℂ → ℂ [⋀^Fin 0]→L[ℝ] ℂ :=
    fun z => ContinuousAlternatingMap.constOfIsEmpty ℝ ℂ (Fin 0) (OMA.W243.ff z)
  have hα : ContDiff ℝ ∞ α := by
    exact (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ ℂ ℂ (Fin 0)).contDiff.comp
      OMA.W243.ff_contDiff
  obtain ⟨C, hC⟩ := H ℂ 0 α hα ⟨1, fun x => by simp [α, OMA.W243.ff_norm]⟩
  obtain ⟨x, hx⟩ : ∃ x : ℂ, x = (((|C| + 1) / 2 : ℝ) : ℂ) := ⟨_, rfl⟩
  have hd : DifferentiableAt ℝ OMA.W243.ff x :=
    (OMA.W243.ff_contDiff.differentiable (by simp)) x
  have hline : HasDerivAt (fun t : ℝ => x + (t : ℂ)) 1 0 := by
    have := ((hasDerivAt_id (0:ℝ)).ofReal_comp).const_add x
    simpa using this
  have h2 := hd.hasFDerivAt.comp_hasDerivAt_of_eq (0:ℝ) hline (by simp)
  have h3 := h2.unique (OMA.W243.ff_line x)
  have hext : extDeriv α x = ContinuousAlternatingMap.ofSubsingleton ℝ ℂ ℂ (0 : Fin 1)
      (fderiv ℝ OMA.W243.ff x) := extDeriv_constOfIsEmpty _ _
  have hb := hC x
  rw [hext, ContinuousAlternatingMap.norm_ofSubsingleton] at hb
  have hle := (fderiv ℝ OMA.W243.ff x).le_opNorm 1
  rw [h3] at hle
  have hn : ‖Complex.exp ((((x.re) ^ 2 : ℝ) : ℂ) * Complex.I) * (((2 * x.re : ℝ) : ℂ) * Complex.I)‖
      = |C| + 1 := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, norm_mul, Complex.norm_I, Complex.norm_real]
    simp [hx]
    rw [abs_of_pos (by positivity)]; ring
  rw [hn] at hle
  simp at hle
  have := le_abs_self C
  linarith
