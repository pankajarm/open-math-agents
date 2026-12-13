import OMAStatements.S_mo_485648
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_485648.main := by
  refine ⟨?_, ?_⟩
  · intro P _ C A hC hA x hx y hy
    by_contra hne
    rcases hC.total hx.1 hy.1 with h | h
    · exact hA hx.2 hy.2 hne h
    · exact hA hy.2 hx.2 (Ne.symm hne) h
  · intro P _ k C hC hcov A hA
    choose f hf using hcov
    have hinj : Set.InjOn f (A : Set P) := by
      intro x hx y hy hxy
      by_contra hne
      have hy' : y ∈ C (f x) := hxy ▸ hf y
      rcases (hC (f x)).total (hf x) hy' with h | h
      · exact hA hx hy hne h
      · exact hA hy hx (Ne.symm hne) h
    have := Finset.card_le_card_of_injOn f (s := A) (t := Finset.univ)
      (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) hinj
    simpa using this
