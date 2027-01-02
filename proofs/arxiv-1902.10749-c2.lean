import OMAStatements.S_arxiv_1902_10749_c2
import Mathlib.Data.Set.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

open OMA.S_arxiv_1902_10749_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_1902_10749_c2.main := by
  intro X P V a A C Z U k F sub hca hc init strict start shrink comp lim stable
  have chain (n i : Nat) : C ⊆ U n i ∧ U n i ⊆ A := by
    induction i with
    | zero =>
      rw [start]
      exact ⟨hca, Set.Subset.rfl⟩
    | succ j ih =>
      have smaller := (shrink n j).trans ih.2
      have hu := init _ (Set.union_subset hca smaller)
      have hs := sub C (U n (j + 1))
      have hi : F (C ∩ U n (j + 1)) ≤ F C := by
        linarith [comp n j ih.1]
      have contain := strict _ Set.inter_subset_left hi
      exact ⟨contain.trans Set.inter_subset_right, smaller⟩
  have lower : C ⊆ Z := by
    intro x hx
    obtain ⟨n, hn⟩ := lim x
    exact (hn n (le_refl _)).mp ((chain n (k n)).1 hx)
  have upper : Z ⊆ A := by
    intro x hx
    obtain ⟨n, hn⟩ := lim x
    exact (chain n (k n)).2 ((hn n (le_refl _)).mpr hx)
  refine ⟨lower, upper, ?_⟩
  have eq := le_antisymm ((stable C lower).trans hc.le) (init Z upper)
  dsimp [F] at eq
  linarith
