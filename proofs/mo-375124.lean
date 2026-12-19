import OMAStatements.S_mo_375124
import Mathlib

namespace OMA.W3006.H375124
open OMA.S_mo_375124
open MeasureTheory Set
open scoped ENNReal

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {f : X → Y}

theorem null_compl_map (hf : MeasurableEmbedding f) (μ : Measure X) :
    (μ.map f) (range f)ᶜ = 0 := by
  rw [hf.map_apply]
  simp

theorem null_compl_of_ac (hf : MeasurableEmbedding f) {ρ : Measure Y} {m : Measure X}
    (h : ρ ≪ m.map f) : ρ (range f)ᶜ = 0 :=
  h (null_compl_map hf m)

theorem map_comap_of_null (hf : MeasurableEmbedding f) {ρ : Measure Y}
    (h : ρ (range f)ᶜ = 0) : (ρ.comap f).map f = ρ := by
  rw [hf.map_comap]
  apply Measure.restrict_eq_self_of_ae_mem
  rw [ae_iff]
  exact h

theorem ac_of_map (hf : MeasurableEmbedding f) {μ m : Measure X} (h : μ.map f ≪ m.map f) :
    μ ≪ m := by
  intro s hs
  have h1 : (m.map f) (f '' s) = 0 := by
    rw [hf.map_apply, hf.injective.preimage_image]
    exact hs
  have h2 := h h1
  rwa [hf.map_apply, hf.injective.preimage_image] at h2

theorem cost_map [MetricSpace X] [MetricSpace Y] (hi : Isometry f) (hf : MeasurableEmbedding f) (ρ : Measure (X × X)) :
    cost (ρ.map (Prod.map f f)) = cost ρ := by
  unfold cost
  rw [(hf.prodMap hf).lintegral_map]
  congr 1
  funext z
  simp [hi.edist_eq]

theorem coupling_map (hf : MeasurableEmbedding f) {ρ : Measure (X × X)} {μ ν : Measure X}
    (h : Coupling ρ μ ν) : Coupling (ρ.map (Prod.map f f)) (μ.map f) (ν.map f) := by
  have hF := (hf.prodMap hf).measurable
  constructor
  · rw [Measure.map_map measurable_fst hF, ← h.1, Measure.map_map hf.measurable measurable_fst]
    rfl
  · rw [Measure.map_map measurable_snd hF, ← h.2, Measure.map_map hf.measurable measurable_snd]
    rfl

theorem coupling_comap (hf : MeasurableEmbedding f) {ρ : Measure (Y × Y)} {μ ν : Measure X}
    (h : Coupling ρ (μ.map f) (ν.map f)) :
    Coupling (ρ.comap (Prod.map f f)) μ ν ∧ (ρ.comap (Prod.map f f)).map (Prod.map f f) = ρ := by
  have hF := hf.prodMap hf
  have hnull : ρ (range (Prod.map f f))ᶜ = 0 := by
    rw [range_prodMap]
    have hsub : (range f ×ˢ range f)ᶜ ⊆ Prod.fst ⁻¹' (range f)ᶜ ∪ Prod.snd ⁻¹' (range f)ᶜ := by
      intro z hz
      simp only [mem_compl_iff, mem_prod, not_and_or] at hz
      rcases hz with hz | hz
      · exact Or.inl hz
      · exact Or.inr hz
    refine le_antisymm (le_trans (measure_mono hsub) (le_trans (measure_union_le _ _) ?_)) bot_le
    have e1 : ρ (Prod.fst ⁻¹' (range f)ᶜ) = 0 := by
      rw [← Measure.map_apply measurable_fst hf.measurableSet_range.compl, h.1]
      exact null_compl_map hf μ
    have e2 : ρ (Prod.snd ⁻¹' (range f)ᶜ) = 0 := by
      rw [← Measure.map_apply measurable_snd hf.measurableSet_range.compl, h.2]
      exact null_compl_map hf ν
    rw [e1, e2, add_zero]
  have hmc : (ρ.comap (Prod.map f f)).map (Prod.map f f) = ρ := by
    rw [hF.map_comap]
    apply Measure.restrict_eq_self_of_ae_mem
    rw [ae_iff]
    exact hnull
  refine ⟨⟨?_, ?_⟩, hmc⟩
  · have : ((ρ.comap (Prod.map f f)).map Prod.fst).map f = μ.map f := by
      rw [Measure.map_map hf.measurable measurable_fst, ← h.1]
      conv_rhs => rw [← hmc]
      rw [Measure.map_map measurable_fst hF.measurable]
      rfl
    have h2 := congrArg (Measure.comap f) this
    rwa [hf.comap_map, hf.comap_map] at h2
  · have : ((ρ.comap (Prod.map f f)).map Prod.snd).map f = ν.map f := by
      rw [Measure.map_map hf.measurable measurable_snd, ← h.2]
      conv_rhs => rw [← hmc]
      rw [Measure.map_map measurable_snd hF.measurable]
      rfl
    have h2 := congrArg (Measure.comap f) this
    rwa [hf.comap_map, hf.comap_map] at h2

theorem w2sq_map [MetricSpace X] [MetricSpace Y] (hi : Isometry f) (hf : MeasurableEmbedding f) (μ ν : Measure X) :
    w2sq (μ.map f) (ν.map f) = w2sq μ ν := by
  unfold w2sq
  apply le_antisymm
  · refine le_iInf fun ρ => ?_
    refine iInf_le_of_le ⟨ρ.val.map (Prod.map f f), coupling_map hf ρ.2⟩ ?_
    rw [cost_map hi hf]
  · refine le_iInf fun ρ => ?_
    obtain ⟨hc, hmc⟩ := coupling_comap hf ρ.2
    refine iInf_le_of_le ⟨ρ.val.comap (Prod.map f f), hc⟩ ?_
    conv_rhs => rw [← hmc]
    rw [cost_map hi hf]

theorem invDensity_map_ae (hf : MeasurableEmbedding f) (D : ℝ) (μ m : Measure X)
    [SigmaFinite μ] [SigmaFinite m] :
    ∀ᵐ x ∂m, invDensity D (μ.map f) (m.map f) (f x) = invDensity D μ m x := by
  filter_upwards [hf.rnDeriv_map μ m] with x hx
  unfold invDensity
  rw [hx]

theorem renyi_map (hf : MeasurableEmbedding f) (D : ℝ) (μ m : Measure X)
    [SigmaFinite μ] [SigmaFinite m] (hμ : μ ≪ m) :
    renyi D (μ.map f) (m.map f) = renyi D μ m := by
  unfold renyi
  rw [hf.lintegral_map]
  exact lintegral_congr_ae (hμ.ae_le (invDensity_map_ae hf D μ m))

theorem distortion_map [MetricSpace X] [MetricSpace Y] (hi : Isometry f) (hf : MeasurableEmbedding f) (K D : ℝ) (t : Time)
    (μ ν m : Measure X) [SigmaFinite μ] [SigmaFinite ν] [SigmaFinite m]
    (π : Measure (X × X)) (hπ : Coupling π μ ν) (hμ : μ ≪ m) (hν : ν ≪ m) :
    distortion K D t (μ.map f) (ν.map f) (m.map f) (π.map (Prod.map f f)) =
      distortion K D t μ ν m π := by
  unfold distortion
  rw [(hf.prodMap hf).lintegral_map]
  apply lintegral_congr_ae
  have h1 : ∀ᵐ z ∂π, invDensity D (μ.map f) (m.map f) (f z.1) = invDensity D μ m z.1 := by
    refine ae_of_ae_map (p := fun x => invDensity D (μ.map f) (m.map f) (f x) =
      invDensity D μ m x) measurable_fst.aemeasurable ?_
    rw [hπ.1]
    exact hμ.ae_le (invDensity_map_ae hf D μ m)
  have h2 : ∀ᵐ z ∂π, invDensity D (ν.map f) (m.map f) (f z.2) = invDensity D ν m z.2 := by
    refine ae_of_ae_map (p := fun x => invDensity D (ν.map f) (m.map f) (f x) =
      invDensity D ν m x) measurable_snd.aemeasurable ?_
    rw [hπ.2]
    exact hν.ae_le (invDensity_map_ae hf D ν m)
  filter_upwards [h1, h2] with z h1 h2
  simp only [Prod.map_fst, Prod.map_snd, hi.dist_eq, h1, h2]

theorem P2_map [MetricSpace X] [MetricSpace Y] (hi : Isometry f) (hf : MeasurableEmbedding f) {μ : Measure X} (h : P2 μ) :
    P2 (μ.map f) := by
  obtain ⟨hp, x0, hx0⟩ := h
  refine ⟨Measure.isProbabilityMeasure_map hf.measurable.aemeasurable, f x0, ?_⟩
  rw [hf.memLp_map_measure_iff]
  have : ((fun y => dist (f x0) y) ∘ f) = fun x => dist x0 x := by
    funext x
    simp [hi.dist_eq]
  rw [this]
  exact hx0

theorem P2_of_map [MetricSpace X] [MetricSpace Y] [BorelSpace X] (hi : Isometry f) (hf : MeasurableEmbedding f) {μ : Measure X} [Nonempty X]
    (h : P2 (μ.map f)) : P2 μ := by
  obtain ⟨hp, y, hy⟩ := h
  have hprob : IsProbabilityMeasure μ := by
    constructor
    have := hp.measure_univ
    rwa [hf.map_apply, preimage_univ] at this
  refine ⟨hprob, Classical.arbitrary X, ?_⟩
  set x0 := Classical.arbitrary X
  rw [hf.memLp_map_measure_iff] at hy
  have hg : MemLp (fun x => dist (f x0) y + dist y (f x)) 2 μ :=
    (memLp_const (dist (f x0) y)).add hy
  refine hg.of_le ((continuous_const.dist continuous_id).aestronglyMeasurable) ?_
  refine Filter.Eventually.of_forall fun x => ?_
  simp only [Real.norm_eq_abs]
  rw [abs_of_nonneg dist_nonneg, abs_of_nonneg (add_nonneg dist_nonneg dist_nonneg)]
  rw [← hi.dist_eq]
  exact dist_triangle _ _ _

end OMA.W3006.H375124

open OMA.S_mo_375124 OMA.W3006.H375124 MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_375124.main := by
  intro X Y _ _ _ _ _ _ f hi hf m _ K N hN
  constructor
  · intro hX μ' ν' hμ' hν' hμ'm hν'm
    have hne : Nonempty X := by
      by_contra hcon
      rw [not_nonempty_iff] at hcon
      have h1 := hμ'.1.measure_univ
      have h2 : μ' Set.univ = 0 := hμ'm (by simp [Measure.eq_zero_of_isEmpty m])
      rw [h2] at h1
      exact zero_ne_one h1
    obtain ⟨μ, rfl⟩ : ∃ μ : Measure X, μ.map f = μ' :=
      ⟨_, map_comap_of_null hf (null_compl_of_ac hf hμ'm)⟩
    obtain ⟨ν, rfl⟩ : ∃ ν : Measure X, ν.map f = ν' :=
      ⟨_, map_comap_of_null hf (null_compl_of_ac hf hν'm)⟩
    have hμ := P2_of_map hi hf hμ'
    have hν := P2_of_map hi hf hν'
    have hμm := ac_of_map hf hμ'm
    have hνm := ac_of_map hf hν'm
    have := hμ.1
    have := hν.1
    obtain ⟨π, γ, hc, hcost, h0, h1, hγ, hw, hdist⟩ := hX μ ν hμ hν hμm hνm
    refine ⟨π.map (Prod.map f f), fun t => (γ t).map f, coupling_map hf hc, ?_, ?_, ?_,
      fun t => ⟨P2_map hi hf (hγ t).1, (hγ t).2.map hf.measurable⟩, ?_, ?_⟩
    · rw [cost_map hi hf, hcost, w2sq_map hi hf]
    · dsimp only
      rw [h0]
    · dsimp only
      rw [h1]
    · intro s t
      dsimp only
      rw [w2sq_map hi hf, w2sq_map hi hf, hw s t]
    · intro t D hD
      have := (hγ t).1.1
      dsimp only
      rw [distortion_map hi hf K D t μ ν m π hc hμm hνm, renyi_map hf D (γ t) m (hγ t).2]
      exact hdist t D hD
  · intro hY μ ν hμ hν hμm hνm
    have hne : Nonempty X := by
      by_contra hcon
      rw [not_nonempty_iff] at hcon
      have h1 := hμ.1.measure_univ
      rw [Measure.eq_zero_of_isEmpty μ] at h1
      exact zero_ne_one h1
    have := hμ.1
    have := hν.1
    obtain ⟨π', γ', hc', hcost', h0', h1', hγ', hw', hdist'⟩ := hY (μ.map f) (ν.map f)
      (P2_map hi hf hμ) (P2_map hi hf hν) (hμm.map hf.measurable) (hνm.map hf.measurable)
    obtain ⟨hc, hmc⟩ := coupling_comap hf hc'
    have eγ : ∀ t, ((γ' t).comap f).map f = γ' t := fun t =>
      map_comap_of_null hf (null_compl_of_ac hf (hγ' t).2)
    have hγP : ∀ t, P2 ((γ' t).comap f) := fun t =>
      P2_of_map hi hf (by rw [eγ t]; exact (hγ' t).1)
    have hγm : ∀ t, (γ' t).comap f ≪ m := fun t =>
      ac_of_map hf (by rw [eγ t]; exact (hγ' t).2)
    refine ⟨π'.comap (Prod.map f f), fun t => (γ' t).comap f, hc, ?_, ?_, ?_,
      fun t => ⟨hγP t, hγm t⟩, ?_, ?_⟩
    · rw [← cost_map hi hf, hmc, hcost', w2sq_map hi hf]
    · dsimp only
      rw [h0', hf.comap_map]
    · dsimp only
      rw [h1', hf.comap_map]
    · intro s t
      dsimp only
      rw [← w2sq_map hi hf, eγ s, eγ t, hw' s t, w2sq_map hi hf]
    · intro t D hD
      have := (hγP t).1
      dsimp only
      rw [← distortion_map hi hf K D t μ ν m _ hc hμm hνm, hmc, ← renyi_map hf D _ m (hγm t),
        eγ t]
      exact hdist' t D hD
