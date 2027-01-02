import OMAStatements.S_arxiv_1908_07946_c2
import Mathlib.Algebra.Group.Hom.Defs

open OMA.S_arxiv_1908_07946_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_1908_07946_c2.main := by
  intro G H _ _ S T d ρ i r δ hd hρ retr hi hr hyp dim
  have sendPath {A B : Type} [Group A] [Group B] (U : A → Prop) (V : B → Prop)
      (f : A →* B) (hf : ∀ z, U z → V (f z))
      (n : Nat) (x y : A) (p : path U n x y) : path V n (f x) (f y) := by
    induction n generalizing x with
    | zero => exact congrArg f p
    | succ n ih =>
      obtain ⟨z, hz, rest⟩ := p
      refine ⟨f z, hf _ hz, ?_⟩
      rw [← map_mul]
      exact ih _ rest
  have iso (x y) : d (i x) (i y) = ρ x y := by
    apply Nat.le_antisymm
    · exact (hd _ _ _).mpr
        (sendPath T S i hi _ _ _ ((hρ x y _).mp (Nat.le_refl _)))
    · have p := sendPath S T r hr _ _ _ ((hd (i x) (i y) _).mp (Nat.le_refl _))
      rw [retr, retr] at p
      exact (hρ _ _ _).mpr p
  refine ⟨iso, ?_, ?_⟩
  · intro a b c e
    simpa only [iso] using hyp (i a) (i b) (i c) (i e)
  · intro R
    obtain ⟨D, I, col, piece, bound⟩ := dim R
    refine ⟨D, I, col, fun x => piece (i x), ?_⟩
    intro x y
    simpa only [iso] using bound (i x) (i y)
