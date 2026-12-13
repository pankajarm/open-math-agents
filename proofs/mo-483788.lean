import OMAStatements.S_mo_483788
import Mathlib
-- Credit: @pankajarm
namespace OMA.X217w8D

open OMA.S_mo_483788

theorem left_filter {V : Type} [Fintype V] [DecidableEq V] (E : V → V → Prop) [DecidableRel E]
    (u : V) :
    (Finset.univ.filter fun y : V ⊕ V => (bipartiteDouble E).Adj (.inl u) y) =
      (Finset.univ.filter fun v : V => E u v).map Function.Embedding.inr := by
  ext y
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
    Function.Embedding.inr_apply]
  rcases y with y | y
  · constructor
    · intro h; exact h.elim
    · rintro ⟨_, _, h⟩; cases h
  · constructor
    · intro h; exact ⟨y, h, rfl⟩
    · rintro ⟨w, hw, h⟩; cases h; exact hw

theorem right_filter {V : Type} [Fintype V] [DecidableEq V] (E : V → V → Prop) [DecidableRel E]
    (v : V) :
    (Finset.univ.filter fun x : V ⊕ V => (bipartiteDouble E).Adj (.inr v) x) =
      (Finset.univ.filter fun u : V => E u v).map Function.Embedding.inl := by
  ext y
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
    Function.Embedding.inl_apply]
  rcases y with y | y
  · constructor
    · intro h; exact ⟨y, h, rfl⟩
    · rintro ⟨w, hw, h⟩; cases h; exact hw
  · constructor
    · intro h; exact h.elim
    · rintro ⟨_, _, h⟩; cases h

end OMA.X217w8D

theorem OMA.solution : type_of% @OMA.S_mo_483788.main := by
  intro V _ _ E _
  refine ⟨⟨Sum.isLeft, ?_⟩, ?_, ?_, ?_, ?_⟩
  · rintro (x | x) (y | y) h
    · exact h.elim
    · simp
    · simp
    · exact h.elim
  · ext (a | a) (b | b) <;>
      simp [OMA.S_mo_483788.bipartiteAdj, OMA.S_mo_483788.digraphAdj, Matrix.fromBlocks]
  · intro u
    rw [OMA.X217w8D.left_filter, Finset.card_map]
  · intro v
    rw [OMA.X217w8D.right_filter, Finset.card_map]
  · exact ⟨Equiv.subtypeEquivRight (fun f => Iff.rfl)⟩
