import OMAStatements.S_mo_331452
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_331452.main := by
  intro E V _ _ _ _
  refine ⟨?_, ?_, ?_⟩
  · intro L Li ω A a y x u hL ha hy h
    have h1 := (hL.hasFDerivAt.clm_apply hy.hasFDerivAt).add ha.hasFDerivAt
    have h2 : fderiv ℝ (fun z => L z (y z) + a z) x = _ := h1.fderiv
    simp only [OMA.S_mo_331452.D, OMA.S_mo_331452.A', OMA.S_mo_331452.ω', h2]
    simp [h, map_add]
    abel
  · intro L Li ω A y x u hL hy h
    have h1 := (hL.hasFDerivAt.clm_apply hy.hasFDerivAt).neg
    have h2 : fderiv ℝ (fun z => -(L z (y z))) x = _ := h1.fderiv
    simp only [OMA.S_mo_331452.D, OMA.S_mo_331452.A', OMA.S_mo_331452.ω', h2]
    simp [h, map_add]
    abel
  · intro ω A y x u v hy hω hA e
    have hy1 : Differentiable ℝ y := hy.differentiable (by norm_num)
    have hy2 : Differentiable ℝ (fderiv ℝ y) :=
      (hy.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
    have key : ∀ p q : E, fderiv ℝ (fun z => e z q) x p =
        fderiv ℝ (fderiv ℝ y) x p q + (ω x q (fderiv ℝ y x p) + fderiv ℝ (fun z => ω z q) x p (y x))
          + fderiv ℝ (fun z => A z q) x p := by
      intro p q
      have a1 := (hy2 x).hasFDerivAt.clm_apply (hasFDerivAt_const q x)
      have hw : DifferentiableAt ℝ (fun z => ω z q) x :=
        (hω x).clm_apply (differentiableAt_const q)
      have ha : DifferentiableAt ℝ (fun z => A z q) x :=
        (hA x).clm_apply (differentiableAt_const q)
      have a2 := hw.hasFDerivAt.clm_apply (hy1 x).hasFDerivAt
      have h1 := (a1.add a2).add ha.hasFDerivAt
      have h2 : fderiv ℝ (fun z => e z q) x = _ := h1.fderiv
      rw [h2]
      simp
    have sym : fderiv ℝ (fderiv ℝ y) x u v = fderiv ℝ (fderiv ℝ y) x v u :=
      (hy.contDiffAt.isSymmSndFDerivAt (by simp)) u v
    rw [key u v, key v u, sym]
    simp only [e, OMA.S_mo_331452.D, map_add, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply]
    abel
