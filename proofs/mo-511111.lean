import OMAStatements.S_mo_511111
import Mathlib.CategoryTheory.Limits.Shapes.KernelPair

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_511111.main := by
  intro C _ A X m
  constructor
  · intro hm
    exact CategoryTheory.IsKernelPair.id_of_mono m
  · intro h
    exact CategoryTheory.IsKernelPair.mono_of_isIso_fst (f := m) h
