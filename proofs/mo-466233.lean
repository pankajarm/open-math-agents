import OMAStatements.S_mo_466233
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_466233.main := by
  intro V ι _ _ _ _ _ _ W X hW hX e
  have : CompactSpace X := isCompact_iff_compactSpace.mp hX
  have : NormalSpace X := inferInstance
  have : TietzeExtension W := TietzeExtension.of_homeo e
  let s : Set X := {x | (x : V) ∈ W}
  have hs : IsClosed s := hW.preimage continuous_subtype_val
  let f : C(s, W) := ⟨fun x => ⟨x.1.1, x.2⟩, by fun_prop⟩
  obtain ⟨g, hg⟩ := ContinuousMap.exists_restrict_eq hs f
  refine ⟨g, fun x hx => ?_⟩
  have := congrArg (fun h : C(s, W) => h ⟨x, hx⟩) hg
  simpa [f] using this
