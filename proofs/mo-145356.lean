import OMAStatements.S_mo_145356
import Mathlib

open Finset OMA.S_mo_145356

theorem OMA.solution : type_of% @OMA.S_mo_145356.main := by
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_, by decide +kernel, ?_⟩
  · unfold Fits
    decide +kernel
  · unfold FitLowerBound
    decide +kernel
  · intro p hp
    have h0 : moment 0 = 144161 := by decide +kernel
    have h1 : ∃ a, moment 1 = a ∧ moment 2 = moment 2 := ⟨_, rfl, rfl⟩
    have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin 32))) (f := p)
    have e : (∑ i, p i * (1 - p i)) = (∑ i, p i) - ∑ i, p i ^ 2 := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    rw [hp] at hcs e
    simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat] at hcs
    have key : mean - mean ^ 2 / 32 + 1 < variance := by
      have m1 : moment 1 = (moment 1) := rfl
      unfold variance mean
      have a1 : moment 1 = 887180 := by decide +kernel
      have a2 : moment 2 = 6344264 := by decide +kernel
      rw [h0, a1, a2]
      norm_num
    rw [e]
    linarith
