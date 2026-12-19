import OMAStatements.S_mo_226247
import Mathlib
-- Credit: @pankajarm
open Filter Topology

namespace OMA.X258MO226247

theorem chart_zero {X E : Type} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℂ E]
    (c : OpenPartialHomeomorph E X) (F : X → ℂ) (G : E → ℂ)
    (hG : AnalyticOnNhd ℂ G c.source) (hpc : IsPreconnected c.source)
    (hz : ∀ z ∈ c.source, G z = 0 ↔ F (c z) = 0) {x : X} (hx : x ∈ c.target)
    (h0 : ∀ᶠ y in 𝓝 x, F y = 0) : ∀ y ∈ c.target, F y = 0 := by
  have hz' : c.symm x ∈ c.source := c.map_target hx
  have hGe : G =ᶠ[𝓝 (c.symm x)] 0 := by
    have h1 : ∀ᶠ w in 𝓝 (c.symm x), F (c w) = 0 := by
      have ht := (c.continuousAt hz').tendsto
      rw [c.right_inv hx] at ht
      exact ht.eventually h0
    filter_upwards [h1, c.open_source.mem_nhds hz'] with w hw hws
    exact (hz w hws).2 hw
  have hG0 := hG.eqOn_zero_of_preconnected_of_eventuallyEq_zero hpc hz' hGe
  intro y hy
  have h3 := (hz _ (c.map_target hy)).1 (hG0 (c.map_target hy))
  rwa [c.right_inv hy] at h3

theorem no_local_zero {X E ι : Type} [TopologicalSpace X] [ConnectedSpace X]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (c : ι → OpenPartialHomeomorph E X) (hcov : ∀ x, ∃ i, x ∈ (c i).target)
    (hpc : ∀ i, IsPreconnected (c i).source) (F : X → ℂ) (G : ι → E → ℂ)
    (hG : ∀ i, AnalyticOnNhd ℂ (G i) (c i).source)
    (hz : ∀ i, ∀ z ∈ (c i).source, G i z = 0 ↔ F (c i z) = 0)
    (hne : ∃ x, F x ≠ 0) : ∀ x, ¬ (∀ᶠ y in 𝓝 x, F y = 0) := by
  let Z : Set X := {x | ∀ᶠ y in 𝓝 x, F y = 0}
  have hZo : IsOpen Z := isOpen_setOfPred_eventually_nhds
  have hZc : IsClosed Z := by
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro x hx
    obtain ⟨i, hi⟩ := hcov x
    refine ⟨(c i).target, ?_, (c i).open_target, hi⟩
    intro y hy hyZ
    apply hx
    have hall := chart_zero (c i) F (G i) (hG i) (hpc i) (hz i) hy hyZ
    filter_upwards [(c i).open_target.mem_nhds hi] with w hw
    exact hall w hw
  intro x hx
  have hZu := (IsClopen.eq_univ ⟨hZc, hZo⟩ ⟨x, hx⟩ : Z = Set.univ)
  obtain ⟨x0, hx0⟩ := hne
  have hx0Z : x0 ∈ Z := hZu ▸ Set.mem_univ x0
  exact hx0 hx0Z.self_of_nhds

theorem solution' :
    ∀ (X E ι : Type) [TopologicalSpace X] [CompactSpace X] [ConnectedSpace X]
      [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
      (c : ι → OpenPartialHomeomorph E X) (u : ι → E → ℂ),
    (∀ x, ∃ i, x ∈ (c i).target) →
    (∀ i, IsPreconnected (c i).source) →
    (∀ i z, z ∈ (c i).source → u i z ≠ 0) →
    ∀ s : X → ℂ,
    (∀ i, AnalyticOnNhd ℂ (fun z => s (c i z) * u i z) (c i).source) →
    (∃ x, s x ≠ 0) →
    ((∃ t : X → ℂ, (∀ i, AnalyticOnNhd ℂ (fun z => t (c i z) / u i z) (c i).source) ∧
      ∃ x, t x ≠ 0) ↔ ∀ x, s x ≠ 0) := by
  intro X E ι _ _ _ _ _ _ c u hcov hpc hu s hs hsne
  constructor
  · rintro ⟨t, ht, x1, hx1⟩
    have hFa : ∀ i, AnalyticOnNhd ℂ (fun z => s (c i z) * t (c i z)) (c i).source := by
      intro i
      refine ((hs i).mul (ht i)).congr (c i).open_source ?_
      intro z hz
      have := hu i z hz
      field_simp
    have hFc : Continuous (fun x => s x * t x) := continuous_iff_continuousAt.2 fun x => by
      obtain ⟨i, hi⟩ := hcov x
      rw [(c i).continuousAt_iff_continuousAt_comp_right hi]
      exact (hFa i _ ((c i).map_target hi)).continuousAt
    obtain ⟨xm, -, hmax⟩ :=
      isCompact_univ.exists_isMaxOn Set.univ_nonempty hFc.norm.continuousOn
    rw [isMaxOn_iff] at hmax
    have hconst : ∀ x, s x * t x = s xm * t xm := by
      let M : Set X := {x | s x * t x = s xm * t xm}
      have hMo : IsOpen M := by
        rw [isOpen_iff_forall_mem_open]
        intro x hx
        obtain ⟨i, hi⟩ := hcov x
        refine ⟨(c i).target, ?_, (c i).open_target, hi⟩
        intro y hy
        have hzs := (c i).map_target hi
        have heq := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm (hpc i) (c i).open_source
          (hFa i).differentiableOn hzs ?_ ((c i).map_target hy)
        · simp only [Function.const, (c i).right_inv hy, (c i).right_inv hi] at heq
          show _ = _
          rw [heq]
          exact hx
        · rw [isMaxOn_iff]
          intro w _
          simp only [Function.comp, (c i).right_inv hi]
          rw [show s x * t x = s xm * t xm from hx]
          exact hmax _ (Set.mem_univ _)
      have hMu := (IsClopen.eq_univ ⟨isClosed_eq hFc continuous_const, hMo⟩ ⟨xm, rfl⟩ :
        M = Set.univ)
      intro x
      have hx : x ∈ M := hMu ▸ Set.mem_univ x
      exact hx
    by_cases hk : s xm * t xm = 0
    · exfalso
      have hF0 : ∀ x, s x * t x = 0 := fun x => (hconst x).trans hk
      have hns := no_local_zero c hcov hpc s (fun i z => s (c i z) * u i z) hs
        (fun i z hz => by simp [hu i z hz]) hsne
      obtain ⟨i, hi⟩ := hcov x1
      have hz1 := (c i).map_target hi
      have hh : t (c i ((c i).symm x1)) / u i ((c i).symm x1) ≠ 0 := by
        rw [(c i).right_inv hi]
        exact div_ne_zero hx1 (hu i _ hz1)
      have hev := (ht i _ hz1).continuousAt.eventually_ne hh
      apply hns x1
      have hm := (c i).map_nhds_eq hz1
      rw [(c i).right_inv hi] at hm
      rw [← hm, Filter.eventually_map]
      filter_upwards [hev] with w hw
      have htw : t (c i w) ≠ 0 := by
        intro h; apply hw; simp [h]
      have := hF0 (c i w)
      rcases mul_eq_zero.1 this with h | h
      · exact h
      · exact absurd h htw
    · intro x hx
      apply hk
      rw [← hconst x, hx, zero_mul]
  · intro hne
    obtain ⟨x0, -⟩ := hsne
    refine ⟨fun x => (s x)⁻¹, fun i => ?_, x0, inv_ne_zero (hne x0)⟩
    have := (hs i).inv (fun z hz => mul_ne_zero (hne _) (hu i z hz))
    refine this.congr (c i).open_source ?_
    intro z _
    simp [div_eq_mul_inv, mul_comm]

end OMA.X258MO226247

theorem OMA.solution : type_of% @OMA.S_mo_226247.main := OMA.X258MO226247.solution'
