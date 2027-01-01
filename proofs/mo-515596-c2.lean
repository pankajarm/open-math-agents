import OMAStatements.S_mo_515596_c2
import Mathlib

open Nat.Partrec in
theorem OMA.solution : type_of% @OMA.S_mo_515596_c2.main := by
  rintro ⟨f, hf, hb⟩
  apply ComputablePred.halting_problem 0
  have key : (fun c : Code => (c.eval 0).Dom) =
      fun c => (Code.evaln (f c) c 0).isSome = true := by
    funext c
    apply propext
    constructor
    · intro h
      obtain ⟨k, hk, hs⟩ := hb c h
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hs
      have := Code.evaln_mono hk (x := x) (by rw [hx]; rfl)
      exact Option.isSome_iff_exists.2 ⟨x, this⟩
    · intro h
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 h
      have := Code.evaln_sound (x := x) (by rw [hx]; rfl)
      exact Part.dom_iff_mem.2 ⟨x, this⟩
  rw [ComputablePred.computable_iff]
  refine ⟨fun c => (Code.evaln (f c) c 0).isSome, ?_, key⟩
  exact Primrec.option_isSome.to_comp.comp
    (Code.primrec_evaln.to_comp.comp ((hf.pair Computable.id).pair (Computable.const 0)))
