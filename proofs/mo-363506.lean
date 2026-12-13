import OMAStatements.S_mo_363506
import Mathlib
-- Credit: @pankajarm

open Filter Topology

theorem OMA.x207w6_extend (F : Finset ℂ) : ∀ g : ℂ → ℂ, DifferentiableOn ℂ g (F : Set ℂ)ᶜ →
    (∀ z : ℂ, z ∉ F → ‖g z‖ ≤ 1) →
    ∃ G : ℂ → ℂ, Differentiable ℂ G ∧ (∀ z : ℂ, z ∉ F → G z = g z) ∧ ∀ z, ‖G z‖ ≤ 1 := by
  induction F using Finset.induction_on with
  | empty =>
    intro g hg hb
    refine ⟨g, ?_, fun z _ => rfl, fun z => hb z (by simp)⟩
    intro z
    exact (hg z (by simp)).differentiableAt (by simp)
  | insert c F hc ih =>
    intro g hg hb
    have hs : ((F : Set ℂ)ᶜ) ∈ 𝓝 c :=
      (F.finite_toSet.isClosed.isOpen_compl).mem_nhds (by simpa using hc)
    have hdiff : DifferentiableOn ℂ g ((F : Set ℂ)ᶜ \ {c}) := by
      refine hg.mono ?_
      intro z hz
      simp only [Set.mem_sdiff, Set.mem_compl_iff, Finset.mem_coe, Set.mem_singleton_iff] at hz
      simp [Finset.mem_insert, hz.1, hz.2]
    have hbdd : BddAbove (norm ∘ g '' ((F : Set ℂ)ᶜ \ {c})) := by
      refine ⟨1, ?_⟩
      rintro _ ⟨z, hz, rfl⟩
      simp only [Set.mem_sdiff, Set.mem_compl_iff, Finset.mem_coe, Set.mem_singleton_iff] at hz
      exact hb z (by simp [Finset.mem_insert, hz.1, hz.2])
    have hd' := Complex.differentiableOn_update_limUnder_of_bddAbove hs hdiff hbdd
    set g' := Function.update g c (limUnder (𝓝[≠] c) g) with hg'
    have hb' : ∀ z : ℂ, z ∉ F → ‖g' z‖ ≤ 1 := by
      intro z hz
      by_cases hzc : z = c
      · subst hzc
        have hcont : ContinuousAt g' z := (hd'.differentiableAt hs).continuousAt
        have ht : Tendsto g' (𝓝[≠] z) (𝓝 (g' z)) := hcont.tendsto.mono_left nhdsWithin_le_nhds
        have hev : ∀ᶠ w in 𝓝[≠] z, g' w ∈ Metric.closedBall (0 : ℂ) 1 := by
          filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hs] with w hw1 hw2
          have hw1' : w ≠ z := hw1
          rw [hg', Function.update_of_ne hw1', mem_closedBall_zero_iff]
          exact hb w (by simp only [Set.mem_compl_iff, Finset.mem_coe] at hw2; simp [Finset.mem_insert, hw1', hw2])
        have := Metric.isClosed_closedBall.mem_of_tendsto ht hev
        simpa [mem_closedBall_zero_iff] using this
      · rw [hg', Function.update_of_ne hzc]
        exact hb z (by simp [Finset.mem_insert, hzc, hz])
    obtain ⟨G, hG, hGe, hGb⟩ := ih g' hd' hb'
    refine ⟨G, hG, ?_, hGb⟩
    intro z hz
    have hzc : z ≠ c := fun h => hz (by simp [h])
    have hzF : z ∉ F := fun h => hz (by simp [h])
    rw [hGe z hzF, hg', Function.update_of_ne hzc]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_363506.main) := by
  rintro ⟨F, g, hg, hball, hsurj⟩
  obtain ⟨G, hG, hGe, hGb⟩ := OMA.x207w6_extend F g hg
    (fun z hz => le_of_lt (mem_ball_zero_iff.mp (hball z hz)))
  have hbd : Bornology.IsBounded (Set.range G) := by
    refine Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 1) |>.subset ?_
    rintro _ ⟨z, rfl⟩
    exact mem_closedBall_zero_iff.mpr (hGb z)
  obtain ⟨z1, hz1, h1⟩ := hsurj 0 (by simp)
  obtain ⟨z2, hz2, h2⟩ := hsurj (1/2) (by simp [mem_ball_zero_iff]; norm_num)
  have := hG.apply_eq_apply_of_bounded hbd z1 z2
  rw [hGe z1 hz1, hGe z2 hz2, h1, h2] at this
  norm_num at this
