import OMAStatements.S_mo_66593
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_66593.main := by
  intro α _ I hle hmono hidem
  have hsup : ∀ S : Set α, S ⊆ {x : α | I x = x} → sSup S ∈ {x : α | I x = x} := by
    intro S hS
    show I (sSup S) = sSup S
    refine le_antisymm (hle _) (sSup_le fun s hs => ?_)
    have : I s = s := hS hs
    rw [← this]
    exact hmono (le_sSup hs)
  refine ⟨?_, hsup, ?_⟩
  · ext x
    constructor
    · intro hx; exact ⟨x, hx⟩
    · rintro ⟨y, rfl⟩; exact hidem y
  · intro hmeet x y hx hy
    refine ⟨?_, ?_⟩
    · have h := hsup {x, y} (by
        intro z hz
        rcases hz with rfl | rfl
        · exact hx
        · exact hy)
      simpa [sSup_pair] using h
    · rw [hmeet, hx, hy]
