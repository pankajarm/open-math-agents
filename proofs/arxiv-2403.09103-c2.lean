import OMAStatements.S_arxiv_2403_09103_c2
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

open OMA.S_arxiv_2403_09103_c2

private theorem determined {n : ℕ} {C : Type} (e d : Diagram n C)
    (m : e.mate = d.mate) (c : e.color = d.color) : e = d := by
  cases e
  cases d
  simp_all

theorem OMA.solution : type_of% @OMA.S_arxiv_2403_09103_c2.main := by
  intro n C K _ _
  classical
  have separate (d : Diagram n C) : ∃ u : Labels n C, ∀ e, matchesEntry e u ↔ e = d := by
    let u : Labels n C := fun i => (d.color i, min i (d.mate i))
    have pair (i j : Fin n) (h : u i = u j) (ne : j ≠ i) : d.mate i = j := by
      have eq : min i (d.mate i) = min j (d.mate j) := congrArg Prod.snd h
      rcases min_choice i (d.mate i) with l|l <;>
        rcases min_choice j (d.mate j) with r|r <;> rw [l,r] at eq
      · exact False.elim (ne eq.symm)
      · rw [eq,d.swap]
      · exact eq
      · exact False.elim (ne ((show Function.Involutive d.mate from d.swap).injective eq).symm)
    refine ⟨u,?_⟩
    intro e
    constructor
    · intro h
      apply determined
      · funext i
        exact (pair i (e.mate i) (h i).1 (e.avoid i)).symm
      · funext i
        exact (h i).2.symm
    · rintro rfl i
      simp [u,e.same,e.swap,min_comm]
  refine ⟨separate,?_⟩
  intro S a zero d hd
  obtain ⟨u,hu⟩ := separate d
  have eq := zero u
  rw [Finset.sum_eq_single_of_mem d hd] at eq
  · simpa [component,hu] using eq
  · intro e _ ne
    simp [component,hu,ne]
