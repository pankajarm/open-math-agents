import OMAStatements.S_mo_441280
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_441280 in
theorem OMA.solution : type_of% @OMA.S_mo_441280.main := by
  refine ⟨fun R M N _ _ _ _ _ f => ⟨Submodule.ker_mkQ _, fun hf => ⟨f.quotKerEquivOfSurjective hf⟩⟩,
    ?_, ?_, ?_⟩
  · rintro ⟨_ | _⟩
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
  · intro n
    cases n with
    | zero => exact ⟨fun _ => rfl, fun _ => map_zero natToBool⟩
    | succ k =>
      refine ⟨fun h => ?_, fun h => absurd h (Nat.succ_ne_zero k)⟩
      have hv : (natToBool (k + 1)).val = (0 : BooleanSemifield).val := congrArg _ h
      exact absurd hv Bool.noConfusion
  · intro h
    have h12 := h (show natToBool 1 = natToBool 2 from rfl)
    omega
