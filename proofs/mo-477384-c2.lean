import OMAStatements.S_mo_477384_c2
import Mathlib.Init

open OMA.S_mo_477384_c2

theorem OMA.solution : type_of% @OMA.S_mo_477384_c2.main := by
  constructor
  · intro R C W h
    have hf : ∀ c, forced W c ↔ ∀ T, valid W T → T c := by
      intro c
      constructor
      · rintro ⟨r, _, hu⟩ T ht
        obtain ⟨d, hd, htd⟩ := ht r
        exact hu d hd ▸ htd
      · intro hc
        refine Classical.byContradiction fun hn => ?_
        refine hc (fun d => d ≠ c) ?_ rfl
        intro r
        refine Classical.byContradiction fun he => ?_
        have hu : ∀ d, W r d → d = c := by
          intro d hd
          refine Classical.byContradiction fun hne => ?_
          exact he ⟨d, hd, hne⟩
        obtain ⟨d, hd⟩ := h r
        exact hn ⟨r, hu d hd ▸ hd, hu⟩
    refine ⟨hf, ?_⟩
    constructor
    · rintro ⟨S, hs, hl⟩ r
      obtain ⟨c, hw, hc⟩ := hs r
      exact ⟨c, hw, (hf c).mpr fun T ht => hl T ht c hc⟩
    · intro hv
      exact ⟨_, hv, fun T ht c hc => (hf c).mp hc T ht⟩
  · rintro ⟨S, hs, hl⟩
    obtain ⟨c, _, hc⟩ := hs ()
    have ht : valid (fun (_ : Unit) (_ : Bool) => True) (fun b => b = !c) :=
      fun _ => ⟨!c, trivial, rfl⟩
    have he : c = !c := hl _ ht c hc
    cases c <;> contradiction
