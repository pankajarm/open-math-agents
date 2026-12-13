import OMAStatements.S_mo_380999
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_380999.main := by
  intro X _ _ _ A hA
  have hG : ∀ q : ℚ, IsGδ (A q) := by
    intro q
    have := hA {q} isCompact_singleton
    simpa using this
  have hU : (⋃ q : ℚ, A q) = ⋃ n : ℕ, A ((Denumerable.eqv ℚ).symm n) := by
    ext x
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨q, hq⟩
      exact ⟨Denumerable.eqv ℚ q, by simpa using hq⟩
    · rintro ⟨n, hn⟩
      exact ⟨_, hn⟩
  refine ⟨⟨fun n => A ((Denumerable.eqv ℚ).symm n), fun n => hG _, hU⟩, ?_⟩
  exact MeasurableSet.iUnion fun q => (hG q).measurableSet
