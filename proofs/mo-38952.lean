import OMAStatements.S_mo_38952
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_38952.main := by
  refine ⟨(1, 0), by simp, ?_, ?_⟩
  · intro p hp
    have : Fact p.Prime := ⟨hp⟩
    refine ⟨Submodule.span (ZMod p) {((1 : ZMod p), (0 : ZMod p))}, ?_, ?_⟩
    · apply finrank_span_singleton
      simp
    · apply Submodule.subset_span
      simp
  · have hmono : StrictMono (Nat.nth Nat.Prime) := Nat.nth_strictMono Nat.infinite_setOfPred_prime
    have h1 : Filter.Tendsto (fun i : ℕ => ((Nat.nth Nat.Prime i : ℝ) + 1)) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_right _ _
        (tendsto_natCast_atTop_atTop.comp hmono.tendsto_atTop)
    exact (tendsto_inv_atTop_zero.comp h1).cesaro
