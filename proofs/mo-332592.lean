import OMAStatements.S_mo_332592
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_332592.main := by
  intro a ε ha0 ha1 hε
  have hE : {x : ℝ | x ∈ Set.Icc 0 1 ∧ ∃ y ∈ Set.Icc 0 a, |x - y| ≤ ε} =
      Set.Icc 0 (min 1 (a + ε)) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_Icc, le_min_iff]
    constructor
    · rintro ⟨⟨h0, h1⟩, y, ⟨hy0, hya⟩, hxy⟩
      refine ⟨h0, h1, ?_⟩
      have := (abs_le.mp hxy).2
      linarith
    · rintro ⟨h0, h1, h2⟩
      refine ⟨⟨h0, h1⟩, min x a, ⟨le_min h0 ha0, min_le_right _ _⟩, ?_⟩
      rcases le_total x a with h | h
      · rw [min_eq_left h]; simp [hε]
      · rw [min_eq_right h, abs_of_nonneg (by linarith)]; linarith
  refine ⟨hE, ?_⟩
  show MeasureTheory.volume {x : ℝ | x ∈ Set.Icc 0 1 ∧ ∃ y ∈ Set.Icc 0 a, |x - y| ≤ ε} = _
  rw [hE, Real.volume_Icc, sub_zero]
