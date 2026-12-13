import OMAStatements.S_mo_374779
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_374779.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro α β
    constructor
    · rintro ⟨⟨f⟩, ⟨g⟩⟩
      obtain ⟨h, hh⟩ := Function.Embedding.schroeder_bernstein f.injective g.injective
      exact ⟨Equiv.ofBijective h hh⟩
    · rintro ⟨e⟩
      exact ⟨⟨e.toEmbedding⟩, ⟨e.symm.toEmbedding⟩⟩
  · intro α
    refine ⟨⟨⟨fun x => {x}, fun a b h => Set.singleton_injective h⟩⟩, ⟨fun e => ?_⟩⟩
    exact Function.cantor_surjective e e.surjective
  · intro α ⟨_, h⟩
    exact h.false (Equiv.refl α)
  · intro α β ⟨⟨f⟩, h⟩ ⟨⟨g⟩, _⟩
    obtain ⟨k, hk⟩ := Function.Embedding.schroeder_bernstein f.injective g.injective
    exact h.false (Equiv.ofBijective k hk)
