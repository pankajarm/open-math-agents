import OMAStatements.S_mo_357546
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_357546.main := by
  intro Ω _ P _ X Y hY s hs hX
  have h1 : MeasurableSpace.comap (Y s) inferInstance ≤
      ⨆ τ ∈ Set.Icc (0:ℝ) s, MeasurableSpace.comap (Y τ) inferInstance :=
    le_iSup₂_of_le (f := fun τ (_ : τ ∈ Set.Icc (0:ℝ) s) => MeasurableSpace.comap (Y τ) inferInstance)
      s ⟨hs.le, le_rfl⟩ le_rfl
  have h2 : (⨆ τ ∈ Set.Icc (0:ℝ) s, MeasurableSpace.comap (Y τ) inferInstance) ≤ ‹MeasurableSpace Ω› :=
    iSup₂_le fun τ _ => (hY τ).comap_le
  exact (MeasureTheory.condExp_condExp_of_le h1 h2).symm
