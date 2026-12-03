import OMAStatements.S_mo_409040
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_409040.main := by
  intro m r s A E hsurj hzero E₂
  have hker : A.range = E₂.ker := by
    ext y
    simp only [LinearMap.mem_range, LinearMap.mem_ker, E₂, LinearMap.coe_comp,
      Function.comp_apply, LinearMap.snd_apply, LinearEquiv.coe_coe]
    constructor
    · rintro ⟨x, rfl⟩
      exact hzero x
    · intro hy
      obtain ⟨x, hx⟩ := hsurj (E y).1
      refine ⟨x, E.injective ?_⟩
      exact Prod.ext hx ((hzero x).trans hy.symm)
  refine ⟨hker, ?_, ?_⟩
  · have h1 : LinearIndependent ℝ (fun i : Fin r => ((Pi.single i (1:ℝ) : Fin r → ℝ),
        (0 : Fin s → ℝ))) := by
      have := (Pi.basisFun ℝ (Fin r)).linearIndependent
      have h2 := this.map' (LinearMap.inl ℝ (Fin r → ℝ) (Fin s → ℝ)) (LinearMap.ker_eq_bot.mpr
        (LinearMap.inl_injective))
      have e : (fun i : Fin r => ((Pi.single i (1:ℝ) : Fin r → ℝ), (0 : Fin s → ℝ))) =
          (LinearMap.inl ℝ (Fin r → ℝ) (Fin s → ℝ)) ∘ (Pi.basisFun ℝ (Fin r)) := by
        funext i; simp
      rw [e]; exact h2
    exact h1.map' E.symm.toLinearMap E.symm.ker
  · rw [hker]
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      simp [E₂]
    · intro y hy
      simp only [LinearMap.mem_ker, E₂, LinearMap.coe_comp, Function.comp_apply,
        LinearMap.snd_apply, LinearEquiv.coe_coe] at hy
      have hy' : y = E.symm ((E y).1, 0) := by
        rw [← hy]; simp
      rw [hy']
      have : ((E y).1, (0 : Fin s → ℝ)) = ∑ i, (E y).1 i • ((Pi.single i (1:ℝ) : Fin r → ℝ),
          (0 : Fin s → ℝ)) := by
        ext j
        · rw [Prod.fst_sum, Finset.sum_apply]; simp [Pi.single_apply]
        · rw [Prod.snd_sum, Finset.sum_apply]; simp
      rw [this, map_sum]
      refine Submodule.sum_mem _ fun i _ => ?_
      rw [map_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

