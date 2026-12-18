import OMAStatements.S_mo_287595
import Mathlib
-- Credit: @pankajarm

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_287595.main := by
  intro K _ E h0 hnat A _ _ a
  obtain ⟨c, -, hc⟩ := Polynomial.isUnit_iff.mp (E K[X] X).isUnit
  have h1 : (aeval (0 : K) (E K[X] X : K[X]) : K) = (E K (aeval (0 : K) X) : K) :=
    hnat K[X] K (aeval (0 : K)) X
  rw [aeval_X, h0, ← hc, aeval_C] at h1
  have hc1 : c = 1 := by simpa using h1
  have h2 := hnat K[X] A (aeval a) X
  rw [aeval_X, ← hc, aeval_C, hc1, map_one] at h2
  exact Units.ext h2.symm
