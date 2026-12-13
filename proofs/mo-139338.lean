import OMAStatements.S_mo_139338
import Mathlib
-- Credit: @pankajarm

open LinearMap in
theorem OMA.solution : type_of% @OMA.S_mo_139338.main := by
  intro R M _ _ _
  constructor
  · rintro ⟨U, W, hU, hW, hc⟩
    refine ⟨U.projection W hc, Submodule.isIdempotentElem_projection hc, ?_, ?_⟩
    · intro h0
      apply hU
      have := Submodule.range_projection hc
      rw [h0, LinearMap.range_zero] at this
      exact this.symm
    · intro h1
      apply hW
      have := Submodule.ker_projection hc
      rw [h1] at this
      rw [← this]
      exact LinearMap.ker_id
  · rintro ⟨e, he, h0, h1⟩
    have hi : IsIdempotentElem e := he
    refine ⟨range e, ker e, ?_, ?_, hi.isCompl⟩
    · intro h
      apply h0
      ext x
      have : e x ∈ range e := LinearMap.mem_range_self e x
      rw [h] at this
      simpa using this
    · intro h
      apply h1
      ext x
      have hx : x - e x ∈ ker e := by
        rw [LinearMap.mem_ker, map_sub]
        have : e (e x) = e x := congrArg (fun f : Module.End R M => f x) he
        rw [this, sub_self]
      rw [h] at hx
      have : x - e x = 0 := hx
      show e x = x
      exact (sub_eq_zero.mp this).symm
