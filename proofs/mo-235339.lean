import OMAStatements.S_mo_235339
import Mathlib

open Set in
open scoped Manifold ContDiff in
theorem OMA.solution : type_of% @OMA.S_mo_235339.main := by
  intro M n c smooth
  letI := c.toTopologicalSpace
  letI := c.toChartedSpace
  refine ⟨?_, ?_⟩
  · apply isManifold_of_contDiffOn
    intro e e' he he'
    change e ∈ ⋃ (e0 : PartialEquiv M (EuclideanSpace ℝ (Fin n))) (h0 : e0 ∈ c.atlas),
      {c.openPartialHomeomorph e0 h0} at he
    change e' ∈ ⋃ (e0 : PartialEquiv M (EuclideanSpace ℝ (Fin n))) (h0 : e0 ∈ c.atlas),
      {c.openPartialHomeomorph e0 h0} at he'
    simp only [mem_iUnion, mem_singleton_iff] at he he'
    obtain ⟨e0, he0, rfl⟩ := he
    obtain ⟨e1, he1, rfl⟩ := he'
    have h := smooth e0 e1 he0 he1
    simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, range_id,
      preimage_id, inter_univ, Function.id_comp, Function.comp_id]
    exact h
  · constructor
    · intro hT x y hxy
      obtain ⟨A, B, hA, hB, hxA, hyB, hAB⟩ := t2_separation hxy
      let φ := chartAt (EuclideanSpace ℝ (Fin n)) x
      let ψ := chartAt (EuclideanSpace ℝ (Fin n)) y
      refine ⟨φ.target ∩ φ.symm ⁻¹' A, ψ.target ∩ ψ.symm ⁻¹' B,
        φ.isOpen_inter_preimage_symm hA, ψ.isOpen_inter_preimage_symm hB,
        ⟨φ.map_source (mem_chart_source _ x), ?_⟩,
        ⟨ψ.map_source (mem_chart_source _ y), ?_⟩, ?_⟩
      · show φ.symm (φ x) ∈ A
        rw [φ.left_inv (mem_chart_source _ x)]; exact hxA
      · show ψ.symm (ψ y) ∈ B
        rw [ψ.left_inv (mem_chart_source _ y)]; exact hyB
      · refine hAB.mono ?_ ?_
        · rintro z ⟨⟨_, hz⟩, hzs⟩
          have h1 : φ.symm (φ z) ∈ A := hz
          rwa [φ.left_inv hzs] at h1
        · rintro z ⟨⟨_, hz⟩, hzs⟩
          have h1 : ψ.symm (ψ z) ∈ B := hz
          rwa [ψ.left_inv hzs] at h1
    · intro h
      refine ⟨fun x y hxy => ?_⟩
      obtain ⟨U, V, hU, hV, hxU, hyV, hUV⟩ := h x y hxy
      let φ := chartAt (EuclideanSpace ℝ (Fin n)) x
      let ψ := chartAt (EuclideanSpace ℝ (Fin n)) y
      refine ⟨(c.chartAt x) ⁻¹' U ∩ (c.chartAt x).source,
        (c.chartAt y) ⁻¹' V ∩ (c.chartAt y).source, ?_, ?_,
        ⟨hxU, c.mem_chart_source x⟩, ⟨hyV, c.mem_chart_source y⟩, hUV⟩
      · have := φ.isOpen_inter_preimage hU
        rw [inter_comm] at this
        exact this
      · have := ψ.isOpen_inter_preimage hV
        rw [inter_comm] at this
        exact this
