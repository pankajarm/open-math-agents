import OMAStatements.S_mo_450169
import Mathlib
-- Credit: @pankajarm


open Filter MeasureTheory ProbabilityTheory
open scoped Topology

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_450169.main) := by
  intro h
  have hP : OMA.S_mo_450169.IsTransitionFamily (fun _ _ => (Kernel.id : Kernel ℝ ℝ)) := by
    refine ⟨fun s t _ => inferInstance, fun t => rfl, fun s t u _ _ => ?_⟩
    exact Kernel.id_comp _
  have hG : ∀ (P : ℝ → ℝ → Kernel ℝ ℝ), (∀ s t, P s t = Kernel.id) →
      OMA.S_mo_450169.HasGenerator P (fun _ _ _ => 0) := by
    intro P hP t _ f _ x
    simp only [hP, Kernel.id_apply, integral_dirac, sub_self, zero_div]
    exact tendsto_const_nhds
  have := @h (Measure.dirac 0) inferInstance
    ⟨fun _ => inferInstance, fun _ _ _ => le_rfl, fun _ => le_rfl⟩
    (fun _ _ => 0) (fun _ _ => Kernel.id) (fun _ => Kernel.id)
    (fun _ _ _ => 0) (fun _ _ => 0) 1 hP hP (fun _ => measurable_const)
    (Filter.Eventually.of_forall fun _ => continuous_const)
    (by
      intro s t _ _ f
      simp only [Kernel.id_apply, integral_dirac]
      rw [condExp_const le_rfl])
    (hG _ fun _ _ => rfl) (hG _ fun _ _ => rfl)
    (fun _ _ _ => tendsto_const_nhds)
    (by
      intro t _
      simp [Kernel.Invariant, Measure.dirac_bind Kernel.id.measurable, Kernel.id_apply])
  obtain ⟨ω, hω⟩ := this.exists
  exact absurd (tendsto_nhds_unique tendsto_const_nhds hω) (by norm_num)
