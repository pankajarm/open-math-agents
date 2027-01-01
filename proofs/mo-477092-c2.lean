import OMAStatements.S_mo_477092_c2
import Mathlib.Analysis.Calculus.FDeriv.Bilinear

open OMA.S_mo_477092_c2
open scoped ContDiff

theorem OMA.solution : type_of% @OMA.S_mo_477092_c2.main := by
  intro n L _ _ _ B V W hV _
  constructor
  · intro f g a hf hg
    have df := hf.differentiable (by simp)
    have dg := hg.differentiable (by simp)
    refine ⟨(hf.fderiv_right (m := ∞) (by simp)).clm_apply hV,?_,?_,?_,?_,?_⟩
    · funext x
      simp [D,fderiv_add (df x) (dg x)]
    · funext x
      simp [D,fderiv_const_smul (df x)]
    · funext x
      simp [D]
    · funext x
      simp [D]
    · funext x
      unfold D
      rw [B.fderiv_of_bilinear (df x) (dg x)]
      rfl
  · constructor
    · rintro ⟨h,_,hh⟩
      obtain ⟨b,hb⟩ := exists_ne (0 : L)
      funext x i
      let c : Space n →L[ℝ] ℝ := ContinuousLinearMap.proj i
      let l : Space n →L[ℝ] L := c.smulRight b
      have e := hh (fun y => l y - l x) (l.contDiff.sub contDiff_const) x
      simp only [D,fderiv_sub_const,l.fderiv,sub_self,map_zero,
        ContinuousLinearMap.zero_apply,sub_eq_zero] at e
      exact smul_left_injective ℝ hb e
    · rintro rfl
      exact ⟨fun _ => 0,contDiff_const,fun f _ x => by simp⟩
