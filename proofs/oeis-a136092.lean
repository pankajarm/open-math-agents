import OMAStatements.S_oeis_a136092
import Mathlib

theorem OMA.W205.walks_zero : OMA.S_oeis_a136092.walks 0 = 1 := by
  decide

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a136092.main) := by
  intro h
  have h0 := h.1 0
  have ha : OMA.S_oeis_a136092.a 0 = 1 := OMA.W205.walks_zero
  rw [ha] at h0
  norm_num [Finset.sum_range_succ, Nat.factorial] at h0
