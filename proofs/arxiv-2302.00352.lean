import OMAStatements.S_arxiv_2302_00352
import Mathlib

namespace OMA.W254a
open OMA.S_arxiv_2302_00352

theorem flip_compl {V : Type} (G H : SimpleGraph V) (k : ℕ) :
    IsFlip G H k → IsFlip Gᶜ H k := by
  rintro ⟨part, toggle, hs, h⟩
  refine ⟨part, fun a b => ¬ toggle a b, ⟨fun a b hab hba => hab (hs.symm _ _ hba)⟩, ?_⟩
  intro v w hvw
  rw [h v w hvw, SimpleGraph.compl_adj]
  simp only [ne_eq, hvw, not_false_eq_true, true_and]
  tauto

theorem flip_iff {V : Type} (G : SimpleGraph V) (k : ℕ) :
    (fun H => IsFlip Gᶜ H k) = (fun H => IsFlip G H k) := by
  funext H
  apply propext
  constructor
  · intro h; have := flip_compl Gᶜ H k h; rwa [compl_compl] at this
  · exact flip_compl G H k

theorem self_flip {V : Type} (G : SimpleGraph V) (k : ℕ) (a : Fin k) : IsFlip G G k :=
  ⟨fun _ => a, fun _ _ => False, ⟨fun _ _ h => h⟩, fun v w _ => by simp⟩

theorem compl_flip {V : Type} (G : SimpleGraph V) (k : ℕ) (a : Fin k) : IsFlip G Gᶜ k :=
  ⟨fun _ => a, fun _ _ => True, ⟨fun _ _ h => h⟩, fun v w hvw => by
    simp [SimpleGraph.compl_adj, hvw]⟩

theorem wins_any {V : Type} (legal : SimpleGraph V → Prop) (r : ℕ∞) (G G' : SimpleGraph V)
    (hG : legal G') (hk : ∀ v, Wins legal r G' v) : ∀ v, Wins legal r G v :=
  fun v => Wins.move G v G' hG (fun w _ _ => hk w)

theorem key {V : Type} (G : SimpleGraph V) (r : ℕ∞) (k : ℕ) :
    (∀ v, Wins (fun H => IsFlip G H k) r Gᶜ v) ↔ (∀ v, Wins (fun H => IsFlip G H k) r G v) := by
  constructor
  · intro h v
    cases h v with
    | move _ _ H hH _ =>
      obtain ⟨part, _, _, _⟩ := hH
      exact wins_any _ r G Gᶜ (compl_flip G k (part v)) h v
  · intro h v
    cases h v with
    | move _ _ H hH _ =>
      obtain ⟨part, _, _, _⟩ := hH
      exact wins_any _ r Gᶜ G (self_flip G k (part v)) h v

end OMA.W254a

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_00352.main := by
  intro V _ G r
  unfold OMA.S_arxiv_2302_00352.flipWidth
  congr 1
  ext k
  simp only [Set.mem_ofPred_eq]
  rw [OMA.W254a.flip_iff]
  exact OMA.W254a.key G r k
