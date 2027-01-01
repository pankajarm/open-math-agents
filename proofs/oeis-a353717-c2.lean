import OMAStatements.S_oeis_a353717_c2
import Mathlib.Init

open OMA.S_oeis_a353717_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a353717_c2.main := by
  intro a ha
  obtain ⟨hz,ho,hs⟩ := ha
  have fresh (i j : Nat) (h : i < j) : a i ≠ a j := by
    cases j with
    | zero => omega
    | succ j =>
      cases j with
      | zero =>
        rw [show i = 0 by omega,hz,ho]
        decide
      | succ j => exact (hs j).1.1 i h
  have hinj (i j : Nat) (h : a i = a j) : i = j := by
    rcases Nat.lt_trichotomy i j with hl | he | hg
    · exact False.elim (fresh i j hl h)
    · exact he
    · exact False.elim (fresh j i hg h.symm)
  have hinv (n : Nat) : index a (a n) = (n : Int) := by
    have h : ∃ i, a i = a n := ⟨n,rfl⟩
    unfold index
    rw [dif_pos h, hinj _ n (Classical.choose_spec h)]
  refine ⟨hinj,hinv,?_,?_⟩
  · intro m
    constructor
    · rintro hm ⟨n,rfl⟩
      rw [hinv] at hm
      omega
    · intro hm
      unfold index
      rw [dif_neg hm]
  · intro hall m
    obtain ⟨n,rfl⟩ := hall m
    rw [hinv]
    rfl
