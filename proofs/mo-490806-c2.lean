import OMAStatements.S_mo_490806_c2
import Mathlib

namespace K490806
open scoped Manifold ContDiff Topology
open MeasureTheory

section flat
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

lemma cda (e : OpenPartialHomeomorph E E) (h : ContDiffOn ℝ ∞ e e.source) {x : E} (hx : x ∈ e.source) :
    ContDiffAt ℝ ∞ e x := h.contDiffAt (e.open_source.mem_nhds hx)

lemma da (e : OpenPartialHomeomorph E E) (h : ContDiffOn ℝ ∞ e e.source) {x : E} (hx : x ∈ e.source) :
    HasFDerivAt e (fderiv ℝ e x) x := ((cda e h hx).differentiableAt (by simp)).hasFDerivAt

lemma iffdet (e : OpenPartialHomeomorph E E) (h : ContDiffOn ℝ ∞ e e.source) {x : E} (hx : x ∈ e.source) :
    ContDiffAt ℝ ∞ e.symm (e x) ↔ (fderiv ℝ e x).det ≠ 0 := by
  constructor
  · intro hs
    have h1 := (hs.differentiableAt (by simp)).hasFDerivAt
    have h2 := h1.comp x (da e h hx)
    have h3 : HasFDerivAt (e.symm ∘ e) (ContinuousLinearMap.id ℝ E) x :=
      (hasFDerivAt_id x).congr_of_eventuallyEq (e.eventually_left_inverse hx)
    have h4 := h2.unique h3
    intro h0
    have h5 : LinearMap.det (((fderiv ℝ e.symm (e x)).comp (fderiv ℝ e x) : E →L[ℝ] E) : E →ₗ[ℝ] E) = 1 := by
      rw [h4]; simp
    have h6 := LinearMap.det_comp ((fderiv ℝ e.symm (e x) : E →L[ℝ] E) : E →ₗ[ℝ] E)
      ((fderiv ℝ e x : E →L[ℝ] E) : E →ₗ[ℝ] E)
    have h7 := h6.symm.trans h5
    have h0' : LinearMap.det ((fderiv ℝ e x : E →L[ℝ] E) : E →ₗ[ℝ] E) = 0 := h0
    rw [h0', mul_zero] at h7
    exact zero_ne_one h7
  · intro hd
    refine e.contDiffAt_symm (f₀' := (fderiv ℝ e x).toContinuousLinearEquivOfDetNeZero hd)
      (e.map_source hx) ?_ ?_
    · rw [e.left_inv hx, ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]; exact da e h hx
    · rw [e.left_inv hx]; exact cda e h hx

lemma null [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    (e : OpenPartialHomeomorph E E) (h : ContDiffOn ℝ ∞ e e.source) :
    μ (e '' {x ∈ e.source | (fderiv ℝ e x).det = 0}) = 0 :=
  addHaar_image_eq_zero_of_det_fderivWithin_eq_zero μ
    (fun x hx => (da e h hx.1).hasFDerivWithinAt) (fun x hx => hx.2)

lemma empt (e : OpenPartialHomeomorph E E) (h : ContDiffOn ℝ ∞ e e.source) :
    interior {x ∈ e.source | (fderiv ℝ e x).det = 0} = ∅ := by
  letI : MeasurableSpace E := borel E
  haveI : BorelSpace E := ⟨rfl⟩
  by_contra hne
  obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.2 hne
  have ho : IsOpen (e '' interior {x ∈ e.source | (fderiv ℝ e x).det = 0}) :=
    e.isOpen_image_of_subset_source isOpen_interior fun y hy => (interior_subset hy).1
  have hp := ho.measure_pos (Measure.addHaar : Measure E) ⟨_, x, hx, rfl⟩
  exact hp.ne' (measure_mono_null (Set.image_mono interior_subset) (null _ e h))

end flat

lemma mani (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (M N : Type) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
      [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N] (f : M ≃ₜ N)
      (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f) :
      ∃ U : Set M, IsOpen U ∧ Dense U ∧ IsOpen (f '' U) ∧ Dense (f '' U) ∧
        ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f.symm (f '' U) := by
  let S : Set N := {y | ∃ W, IsOpen W ∧ y ∈ W ∧ ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f.symm W}
  have hSo : IsOpen S := isOpen_iff_forall_mem_open.2 fun y ⟨W, hW, hy, hs⟩ =>
    ⟨W, fun z hz => ⟨W, hW, hz, hs⟩, hW, hy⟩
  have hSs : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f.symm S := fun y ⟨W, hW, hy, hs⟩ =>
    (hs.contMDiffAt (hW.mem_nhds hy)).contMDiffWithinAt
  have him : f '' (f ⁻¹' S) = S := Set.image_preimage_eq _ f.surjective
  have hSd : Dense (f ⁻¹' S) := by
    rw [dense_iff_inter_open]
    intro W hW ⟨x0, hx0⟩
    let c := chartAt E x0
    let d := chartAt E (f x0)
    let e : OpenPartialHomeomorph E E := (c.symm.trans f.toOpenPartialHomeomorph).trans d
    have hsrc : ∀ z, z ∈ e.source ↔ z ∈ c.target ∧ f (c.symm z) ∈ d.source := by
      intro z; simp [e]
    have hev : ∀ z, e z = d (f (c.symm z)) := fun z => rfl
    have hes : ∀ z, e.symm z = c (f.symm (d.symm z)) := fun z => rfl
    have he : ContDiffOn ℝ ∞ e e.source := by
      intro z hz
      obtain ⟨h1, h2⟩ := (hsrc z).1 hz
      have a1 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ c.symm z :=
        contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas x0) h1
      have a2 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ d (f (c.symm z)) :=
        contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (f x0)) h2
      have a3 := (a2.comp z ((hf (c.symm z)).comp z a1)).contDiffAt
      exact a3.contDiffWithinAt
    have hz0 : c x0 ∈ e.source := (hsrc _).2 ⟨mem_chart_target E x0, by
      rw [c.left_inv (mem_chart_source E x0)]; exact mem_chart_source E (f x0)⟩
    -- the open set of the chart lying over `W`
    have hO : IsOpen (e.source ∩ (c.target ∩ c.symm ⁻¹' W)) :=
      e.open_source.inter (c.symm.isOpen_inter_preimage hW)
    obtain ⟨z, hz, hdz⟩ : ∃ z ∈ e.source ∩ (c.target ∩ c.symm ⁻¹' W), (fderiv ℝ e z).det ≠ 0 := by
      by_contra hcon
      push Not at hcon
      have hsub : e.source ∩ (c.target ∩ c.symm ⁻¹' W) ⊆ interior {x ∈ e.source | (fderiv ℝ e x).det = 0} :=
        interior_maximal (fun z hz => ⟨hz.1, hcon z hz⟩) hO
      rw [empt e he] at hsub
      exact hsub ⟨hz0, mem_chart_target E x0, by
        change c.symm (c x0) ∈ W
        rw [c.left_inv (mem_chart_source E x0)]; exact hx0⟩
    refine ⟨c.symm z, hz.2.2, ?_⟩
    -- the determinant stays nonzero near `z`
    have hcont : ContinuousOn (fun z => (fderiv ℝ e z).det) e.source :=
      ContinuousLinearMap.continuous_det.comp_continuousOn
        (he.continuousOn_fderiv_of_isOpen e.open_source (by simp))
    have hV : IsOpen (e.source ∩ (fun z => (fderiv ℝ e z).det) ⁻¹' {0}ᶜ) :=
      hcont.isOpen_inter_preimage e.open_source isOpen_compl_singleton
    set V := e.source ∩ (fun z => (fderiv ℝ e z).det) ⁻¹' {0}ᶜ with hVd
    have hVt : IsOpen (c.symm '' V) := c.symm.isOpen_image_of_subset_source hV fun y hy => ((hsrc y).1 hy.1).1
    refine ⟨f '' (c.symm '' V), f.isOpenMap _ hVt, ⟨_, ⟨z, ⟨hz.1, hdz⟩, rfl⟩, rfl⟩, ?_⟩
    rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    obtain ⟨h1, h2⟩ := (hsrc y).1 hy.1
    have b1 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ d (f (c.symm y)) :=
      contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (f x0)) h2
    have b2 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e.symm (d (f (c.symm y))) :=
      ((iffdet e he hy.1).2 hy.2).contMDiffAt
    have b3 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ c.symm (e.symm (d (f (c.symm y)))) := by
      rw [← hev, e.left_inv hy.1]
      exact contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas x0) h1
    have b4 := ContMDiffAt.comp (f (c.symm y)) (g := c.symm ∘ e.symm) (b3.comp (d (f (c.symm y))) b2) b1
    refine (b4.congr_of_eventuallyEq ?_).contMDiffWithinAt
    have hn : d.source ∩ f.symm ⁻¹' c.source ∈ 𝓝 (f (c.symm y)) :=
      (d.open_source.inter (c.open_source.preimage f.symm.continuous)).mem_nhds
        ⟨h2, by change f.symm (f (c.symm y)) ∈ c.source; rw [f.symm_apply_apply]; exact c.map_target h1⟩
    filter_upwards [hn] with w hw
    change f.symm w = c.symm (e.symm (d w))
    rw [hes, d.left_inv hw.1, c.left_inv hw.2]
  refine ⟨f ⁻¹' S, hSo.preimage f.continuous, hSd, ?_, ?_, ?_⟩
  · rw [him]; exact hSo
  · exact f.surjective.denseRange.dense_image f.continuous hSd
  · rw [him]; exact hSs

end K490806

theorem OMA.solution : type_of% @OMA.S_mo_490806_c2.main := by
  refine ⟨?_, ?_⟩
  · intro E _ _ _ M N _ _ _ _ _ _ f hf
    exact K490806.mani E M N f hf
  · intro E _ _ _ _ _ μ _ e he
    exact ⟨fun x hx => K490806.iffdet e he hx, K490806.empt e he, K490806.null μ e he⟩
