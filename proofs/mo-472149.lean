import OMAStatements.S_mo_472149
import Mathlib
theorem OMA.S_mo_472149.uniq_acyclic {V : Type*} (G : SimpleGraph V)
    (h : ∀ v, ∃! w, G.Adj v w) : G.IsAcyclic := by
  refine SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mpr fun v w hadj => ?_
  rw [SimpleGraph.isBridge_iff]
  apply SimpleGraph.not_reachable_of_neighborSet_left_eq_empty hadj.ne
  ext x
  simp only [SimpleGraph.mem_neighborSet, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff,
    Set.mem_empty_iff_false, iff_false, not_and, not_not]
  intro hx
  obtain ⟨y, _, hy⟩ := h v
  rw [hy x hx, hy w hadj]

theorem OMA.solution : type_of% @OMA.S_mo_472149.main := by
  intro n M hM π
  have hM' : (M.map π.toEmbedding).IsAcyclic := by
    refine OMA.S_mo_472149.uniq_acyclic _ fun v => ?_
    obtain ⟨w, hw, hu⟩ := hM (π.symm v)
    refine ⟨π w, ?_, ?_⟩
    · refine ⟨?_, π.symm v, w, hw, by simp, rfl⟩
      intro h
      have := hw.ne
      apply this
      rw [h]; simp
    · rintro y ⟨-, a, b, hab, ha, rfl⟩
      have : π.symm v = a := by rw [← ha]; simp
      rw [this] at hu
      have hb := hu b hab
      rw [hb]; rfl
  exact hM'
