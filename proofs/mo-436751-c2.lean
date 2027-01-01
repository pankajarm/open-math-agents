import OMAStatements.S_mo_436751_c2
import Mathlib

namespace MO436751C2

open OMA.S_mo_436751_c2

/-- An injection `β ↪ α` induces an injection `Set β ↪ Set α` by direct image. -/
def powEmb {α β : Type} (g : β ↪ α) : Set β ↪ Set α :=
  ⟨Set.image g, Set.image_injective.2 g.injective⟩

/-- Schröder-Bernstein for embeddings. -/
theorem csb {α β : Type} (f : α ↪ β) (g : β ↪ α) : Nonempty (α ≃ β) :=
  Function.Embedding.antisymm f g

/-- WPH_≤ implies WPH (this direction needs no choice beyond Schröder-Bernstein). -/
theorem le_to_wph (h : WPHle) : WPH := by
  intro α β ⟨e⟩
  obtain ⟨f⟩ := h α β ⟨e.toEmbedding⟩
  obtain ⟨g⟩ := h β α ⟨e.symm.toEmbedding⟩
  exact csb f g

/-- WPH implies WPH_≤, using comparability of cardinals. -/
theorem wph_to_le (h : WPH) : WPHle := by
  intro α β ⟨e⟩
  rcases Function.Embedding.total α β with hf | hg
  · exact hf
  · -- `g : β ↪ α` gives `Set β ↪ Set α`; with `e` this gives `Set α ≃ Set β`.
    obtain ⟨g⟩ := hg
    have hP : Nonempty (Set α ≃ Set β) := csb e (powEmb g)
    obtain ⟨u⟩ := h α β hP
    exact ⟨u.toEmbedding⟩

end MO436751C2

theorem OMA.solution : type_of% @OMA.S_mo_436751_c2.main :=
  ⟨MO436751C2.wph_to_le, MO436751C2.le_to_wph⟩
