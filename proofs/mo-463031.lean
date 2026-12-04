import OMAStatements.S_mo_463031
import Mathlib

open CategoryTheory CategoryTheory.Limits in
theorem OMA.solution : type_of% @OMA.S_mo_463031.main := by
  intro C _ _ D _ _ P _ Q _ _ X Y φ
  obtain ⟨ψ, hψ⟩ := Localization.exists_rightFraction Q P.isoModSerre φ
  have hinv : P.isoModSerre.IsInvertedBy Q := Localization.inverts Q P.isoModSerre
  have hiso : IsIso (Q.map ψ.s) := hinv _ ψ.hs
  have hfac : Q.map ψ.s ≫ φ = Q.map ψ.f := by
    rw [hψ]; exact MorphismProperty.RightFraction.map_s_comp_map ψ Q hinv
  refine ⟨ψ.X', ψ.s, ψ.f, ψ.hs, hfac, ?_, ?_⟩
  · have := ObjectProperty.SerreClassLocalization.preservesKernel Q P ψ.f
    have hc := KernelFork.mapIsLimit _ (kernelIsKernel ψ.f) Q
    have h2 := KernelFork.isLimitOfIsLimitOfIff hc φ (asIso (Q.map ψ.s)) (by
      intro W a
      simp only [asIso_hom]
      rw [hfac])
    exact ⟨_, ⟨h2⟩⟩
  · have := ObjectProperty.SerreClassLocalization.preservesCokernel Q P ψ.f
    have hc := CokernelCofork.mapIsColimit _ (cokernelIsCokernel ψ.f) Q
    have h2 := CokernelCofork.isColimitOfIsColimitOfIff' hc φ (by
      intro W a
      rw [← hfac, Category.assoc]
      constructor
      · intro h
        rwa [← cancel_epi (Q.map ψ.s), comp_zero]
      · intro h
        rw [h, comp_zero])
    exact ⟨_, ⟨h2⟩⟩

