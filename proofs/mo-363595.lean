import OMAStatements.S_mo_363595
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_363595.main := by
  intro R _ M _ _ d
  constructor
  · intro h n
    refine ⟨?_, ?_⟩
    · ext x
      have : d n x ∈ LinearMap.ker (d (n + 1)) := by rw [h n]; exact ⟨x, rfl⟩
      simpa using this
    · rw [Submodule.Quotient.subsingleton_iff, h n]
      exact Submodule.comap_subtype_self _
  · intro h n
    obtain ⟨h1, h2⟩ := h n
    rw [Submodule.Quotient.subsingleton_iff] at h2
    apply le_antisymm
    · intro x hx
      have : (⟨x, hx⟩ : LinearMap.ker (d (n + 1))) ∈
          (LinearMap.range (d n)).comap (LinearMap.ker (d (n + 1))).subtype := by
        rw [h2]; trivial
      simpa using this
    · rintro _ ⟨y, rfl⟩
      show d (n + 1) (d n y) = 0
      exact LinearMap.congr_fun h1 y
