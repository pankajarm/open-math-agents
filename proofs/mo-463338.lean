import OMAStatements.S_mo_463338
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_463338.main := by
  intro n d hnd v
  set S := Submodule.span ℝ (Set.range v) with hS
  have hsub : {x : Fin d → ℝ | ‖x‖ ≤ 1 ∧
      ∃ c : Fin n → ℝ, (∀ i, 0 ≤ c i) ∧ x = ∑ i, c i • v i} ⊆ (S : Set (Fin d → ℝ)) := by
    rintro x ⟨-, c, -, rfl⟩
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hne : S ≠ ⊤ := by
    intro htop
    have h1 := finrank_range_le_card (R := ℝ) v
    rw [Set.finrank, ← hS, htop, finrank_top] at h1
    simp at h1
    omega
  constructor
  · rw [Set.eq_empty_iff_forall_notMem]
    intro x hx
    exact hne (S.eq_top_of_nonempty_interior' ⟨x, interior_mono hsub hx⟩)
  · exact MeasureTheory.measure_mono_null hsub (MeasureTheory.Measure.addHaar_submodule _ S hne)

