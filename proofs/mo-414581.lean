import OMAStatements.S_mo_414581
import Mathlib
-- Credit: @pankajarm

theorem OMA.x203w3_sep (D : Type*) [TopologicalSpace D] [CompactSpace D] [T2Space D]
    (x y : D) (hxy : x ≠ y) : ∃ f : C(D, ℝ), f x ≠ f y := by
  obtain ⟨f, hf0, hf1, -⟩ := exists_continuous_zero_one_of_isClosed (isClosed_singleton (x := x))
    (isClosed_singleton (x := y)) (Set.disjoint_singleton.2 hxy)
  refine ⟨f, ?_⟩
  rw [hf0 (Set.mem_singleton x), hf1 (Set.mem_singleton y)]
  norm_num

theorem OMA.x203w3_dense (D : Type*) [TopologicalSpace D] [CompactSpace D] [T2Space D] :
    (OMA.S_mo_414581.separableSubalgebra D).topologicalClosure = ⊤ := by
  apply ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints
  rintro ⟨x1, x2⟩ ⟨y1, y2⟩ hne
  by_cases h1 : x1 = y1
  · have h2 : x2 ≠ y2 := by
      intro h2; exact hne (by rw [h1, h2])
    obtain ⟨g, hg⟩ := OMA.x203w3_sep D x2 y2 h2
    refine ⟨_, ⟨(1 : C(D, ℝ)).comp ContinuousMap.fst * g.comp ContinuousMap.snd,
      Algebra.subset_adjoin ⟨1, g, rfl⟩, rfl⟩, ?_⟩
    simpa using hg
  · obtain ⟨f, hf⟩ := OMA.x203w3_sep D x1 y1 h1
    refine ⟨_, ⟨f.comp ContinuousMap.fst * (1 : C(D, ℝ)).comp ContinuousMap.snd,
      Algebra.subset_adjoin ⟨f, 1, rfl⟩, rfl⟩, ?_⟩
    simpa using hf

theorem OMA.solution : type_of% @OMA.S_mo_414581.main := by
  intro D _ _ _
  exact OMA.x203w3_dense D
