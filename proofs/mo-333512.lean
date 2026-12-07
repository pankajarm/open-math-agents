import OMAStatements.S_mo_333512
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_333512.main := by
  intro n ι s hcl hdisj
  have hpos : Set.Countable {i | 0 < MeasureTheory.volume (s i)} :=
    MeasureTheory.Measure.countable_meas_pos_of_disjoint_iUnion
      (fun i => (hcl i).measurableSet) hdisj
  refine ⟨hpos, fun hunc hnull => hunc ?_⟩
  have : (Set.univ : Set ι) ⊆ {i | 0 < MeasureTheory.volume (s i)} ∪
      {i | MeasureTheory.volume (s i) = 0} := by
    intro i _
    rcases eq_or_ne (MeasureTheory.volume (s i)) 0 with h | h
    · exact Or.inr h
    · exact Or.inl (pos_iff_ne_zero.2 h)
  exact (hpos.union hnull).mono this
