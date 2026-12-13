import OMAStatements.S_mo_412694
import Mathlib
-- Credit: @pankajarm
-- Lambek's lemma, via Mathlib's CategoryTheory.Endofunctor.Algebra.Initial.str_isIso.

open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_412694.main := by
  intro C _ F A h
  exact Endofunctor.Algebra.Initial.str_isIso h
