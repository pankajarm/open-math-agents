import OMAStatements.S_arxiv_2101_04517_c2
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.ExistsUnique
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

open OMA.S_arxiv_2101_04517_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2101_04517_c2.main := by
  intro S F _ _ _ w
  constructor
  · intro hz
    let p (i : S) := (w i (some (i,false)),w i (some (i,true)))
    refine ⟨p,?_,?_⟩
    · funext i x
      have h := hz x (some (i,false)) (some (i,true))
      unfold wedge at h
      rw [Finset.sum_eq_single i] at h
      · simp [boundary,fanDiff] at h
        simp [family,p,fanDiff]
        exact (sub_eq_zero.mp (by linear_combination h))
      · intro j _ hji
        simp [boundary,fanDiff,Ne.symm hji]
      · simp
    · intro q hq
      funext i
      dsimp only [p]
      rw [hq]
      simp [family,fanDiff]
  · rintro ⟨p,rfl,_⟩ x y z
    unfold wedge
    apply Finset.sum_eq_zero
    intro i _
    unfold family boundary
    ring
