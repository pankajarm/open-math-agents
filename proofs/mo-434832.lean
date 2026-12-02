import OMAStatements.S_mo_434832
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_434832.main := fun _ a =>
  orderOf_dvd_of_pow_eq_one (ZMod.pow_totient a)
