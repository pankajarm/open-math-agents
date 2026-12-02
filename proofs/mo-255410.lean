import OMAStatements.S_mo_255410
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_255410.main := by
  intro n b s hconv hsymm hvol
  have fund := ZSpan.isAddFundamentalDomain' b MeasureTheory.volume
  have h : MeasureTheory.volume (ZSpan.fundamentalDomain b) * 2 ^ Module.finrank ℝ (Fin n → ℝ)
      < MeasureTheory.volume s := by
    rw [ZSpan.volume_fundamentalDomain, Module.finrank_fin_fun]
    exact hvol
  have : Countable (Submodule.span ℤ (Set.range b)).toAddSubgroup :=
    inferInstanceAs (Countable (Submodule.span ℤ (Set.range b)))
  obtain ⟨x, hx0, hxs⟩ :=
    MeasureTheory.exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure fund hsymm hconv h
  refine ⟨(x : Fin n → ℝ), x.2, ?_, hxs⟩
  intro h0
  apply hx0
  exact Subtype.ext h0
