import OMAStatements.S_mo_481299
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_481299.main := by
  intro α r s
  constructor
  · intro h
    induction h with
    | intro x _ ih =>
      rintro ⟨X, hx, hX⟩
      obtain ⟨z, hz, hzx⟩ := hX x hx
      exact ih z hzx ⟨X, hz, hX⟩
  · intro h
    by_contra hs
    apply h
    refine ⟨{y | ¬ Acc r y}, hs, ?_⟩
    intro y hy
    by_contra hc
    push Not at hc
    apply hy
    refine Acc.intro y ?_
    intro z hz
    by_contra hz'
    exact hc z hz' hz
