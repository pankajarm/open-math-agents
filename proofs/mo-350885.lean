import OMAStatements.S_mo_350885
import Mathlib
-- Credit: @pankajarm

namespace OMA.Sol_mo_350885

open OMA.S_mo_350885
open scoped ContDiff

noncomputable def eH : OpenPartialHomeomorph Plane Plane :=
  (Real.sinhHomeomorph.prodCongr (Homeomorph.refl ℝ)).toOpenPartialHomeomorph

lemma eH_coe : (eH : Plane → Plane) = fun p => (Real.sinh p.1, p.2) := rfl

lemma eH_symm_coe : (eH.symm : Plane → Plane) = fun p => (Real.arsinh p.1, p.2) := rfl

lemma eH_source : eH.source = Set.univ := rfl

lemma eH_target : eH.target = Set.univ := rfl

noncomputable def Le (p : Plane) : Plane →L[ℝ] Plane :=
  (Real.cosh p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)

lemma hasFDeriv_eH (p : Plane) : HasFDerivAt (eH : Plane → Plane) (Le p) p := by
  rw [eH_coe]
  have h1 : HasFDerivAt (fun q : Plane => Real.sinh q.1)
      (Real.cosh p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    (Real.hasDerivAt_sinh p.1).comp_hasFDerivAt p (hasFDerivAt_fst)
  exact h1.prodMk hasFDerivAt_snd

lemma area_Le (p : Plane) : areaFactor (Le p) = Real.cosh p.1 := by
  simp [areaFactor, Le]

noncomputable def bF : Plane → ℝ := fun q => (Real.cosh q.1)⁻¹

lemma hasFDeriv_bF (p : Plane) :
    HasFDerivAt bF ((-(Real.sinh p.1) / (Real.cosh p.1) ^ 2) •
      ContinuousLinearMap.fst ℝ ℝ ℝ) p := by
  have h : HasDerivAt (fun x : ℝ => (Real.cosh x)⁻¹)
      (-(Real.sinh p.1) / (Real.cosh p.1) ^ 2) p.1 :=
    (Real.hasDerivAt_cosh p.1).inv (Real.cosh_pos p.1).ne'
  exact h.comp_hasFDerivAt p hasFDerivAt_fst

theorem disp : ¬ (type_of% @OMA.S_mo_350885.main) := by
  intro h
  have hcd : ContDiffOn ℝ ∞ (eH : Plane → Plane) eH.source := by
    rw [eH_coe]
    exact ((Real.contDiff_sinh.comp contDiff_fst).prodMk contDiff_snd).contDiffOn
  have hcd' : ContDiffOn ℝ ∞ (eH.symm : Plane → Plane) eH.target := by
    rw [eH_symm_coe]
    exact ((Real.contDiff_arsinh.comp contDiff_fst).prodMk contDiff_snd).contDiffOn
  have hb : ContDiffOn ℝ ∞ bF eH.source := by
    apply ContDiff.contDiffOn
    exact (Real.contDiff_cosh.comp contDiff_fst).inv (fun q => (Real.cosh_pos q.1).ne')
  have hc : ContDiffOn ℝ ∞ (fun _ : Plane => (1 : ℝ)) eH.target := contDiffOn_const
  have hrel : ∀ p ∈ eH.source, (fun _ : Plane => (1 : ℝ)) (eH p) =
      areaFactor (fderiv ℝ eH p) * bF p := by
    intro p _
    rw [(hasFDeriv_eH p).fderiv, area_Le, bF]
    exact (mul_inv_cancel₀ (Real.cosh_pos p.1).ne').symm
  have key := h eH bF (fun _ => 1) hcd hcd' hb hc hrel ((1 : ℝ), (0 : ℝ)) (by simp [eH_source])
  rw [(hasFDeriv_eH _).fderiv, area_Le, (hasFDeriv_bF _).fderiv] at key
  have k2 := congrArg (fun L : Plane →L[ℝ] ℝ => L ((1 : ℝ), (0 : ℝ))) key
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.coe_fst', smul_eq_mul, mul_one] at k2
  rw [fderiv_const_apply] at k2
  simp only [ContinuousLinearMap.zero_apply] at k2
  have hs : (0 : ℝ) < Real.sinh 1 := Real.sinh_pos_iff.2 one_pos
  have hc1 := Real.cosh_pos 1
  have : Real.cosh 1 * (-Real.sinh 1 / Real.cosh 1 ^ 2) < 0 := by
    apply mul_neg_of_pos_of_neg hc1
    exact div_neg_of_neg_of_pos (by linarith) (by positivity)
  linarith

end OMA.Sol_mo_350885

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_350885.main) := OMA.Sol_mo_350885.disp
