import OMAStatements.S_mo_169153
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_169153.main := by
  intro E _ _ _ D k M_D M_E A C hD hMD hME hC
  have p1 : ∀ u : D, A u = ∑ i : Fin k, ∑ j : Fin k, M_E i (A (M_D j u)) := by
    intro u
    calc A u = ∑ i : Fin k, M_E i (A u) := (hME (A u)).symm
      _ = ∑ i : Fin k, M_E i (A (∑ j : Fin k, M_D j u)) := by rw [hMD u]
      _ = ∑ i : Fin k, ∑ j : Fin k, M_E i (A (M_D j u)) := by
        simp only [map_sum]
  have p2 : ∀ u : D, ‖A u‖ ≤ (∑ i : Fin k, ∑ j : Fin k, C i j) * ‖(u : E)‖ := by
    intro u
    rw [p1 u]
    calc ‖∑ i : Fin k, ∑ j : Fin k, M_E i (A (M_D j u))‖
        ≤ ∑ i : Fin k, ‖∑ j : Fin k, M_E i (A (M_D j u))‖ := norm_sum_le _ _
      _ ≤ ∑ i : Fin k, ∑ j : Fin k, ‖M_E i (A (M_D j u))‖ :=
          Finset.sum_le_sum fun i _ => norm_sum_le _ _
      _ ≤ ∑ i : Fin k, ∑ j : Fin k, C i j * ‖(u : E)‖ :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hC i j u
      _ = (∑ i : Fin k, ∑ j : Fin k, C i j) * ‖(u : E)‖ := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_mul]
  have hdense : DenseRange (D.subtype) := by
    unfold DenseRange
    have : Set.range (D.subtype) = (D : Set E) := by
      ext x; simp
    rw [this]
    exact hD
  refine ⟨p1, p2, ?_⟩
  have hn : ∀ u : D, ‖A u‖ ≤ (∑ i : Fin k, ∑ j : Fin k, C i j) * ‖D.subtype u‖ := p2
  refine ⟨A.extendOfNorm D.subtype, ⟨?_, ?_⟩, ?_⟩
  · intro u
    exact LinearMap.extendOfNorm_eq hdense ⟨_, hn⟩ u
  · exact LinearMap.norm_extendOfNorm_apply_le hdense _ hn
  · rintro g ⟨hg, -⟩
    refine (LinearMap.extendOfNorm_unique hdense _ hn g ?_).symm
    ext u
    exact hg u
