import OMAStatements.S_mo_221196_c2
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

open OMA.S_mo_221196_c2

theorem OMA.solution : type_of% @OMA.S_mo_221196_c2.main := by
  intro J M s b C η δ hδ _ hη hj he X
  have hx : deep s X := by
    intro D ε hε
    have hp : 0 < 1 - η := sub_pos.mpr hη
    let k := (D - |b| - C) / (1 - η)
    obtain ⟨t, ht, ht', htj⟩ :=
      hj (min k 0) (min ε δ) (lt_min hε hδ)
    obtain ⟨htε, htδ⟩ := lt_min_iff.mp ht'
    obtain ⟨hs, hm⟩ := he t ht htδ
    have hs' := (ht.trans_le hs).le
    have hneg := htj.trans_le (mul_le_mul_of_nonneg_right (min_le_right k 0) hs')
    rw [zero_mul] at hneg
    have hsmall := htj.trans_le (mul_le_mul_of_nonneg_right (min_le_left k 0) hs')
    have hmul := mul_lt_mul_of_pos_left hsmall hp
    rw [← mul_assoc, show (1 - η) * k = D - |b| - C from
      mul_div_cancel₀ _ hp.ne'] at hmul
    have hb : b*t ≤ |b| * s t :=
      (mul_le_mul_of_nonneg_right (le_abs_self b) ht.le).trans
        (mul_le_mul_of_nonneg_left hs (abs_nonneg b))
    refine ⟨t, ht, htε, ?_⟩
    dsimp [X]
    linarith only [hm hneg, hmul, hb]
  refine ⟨hx, fun _ h => h.1.le, ?_⟩
  intro L hl
  apply le_of_not_gt
  intro hL
  obtain ⟨t, ht, htL, hn⟩ := hx 0 L hL
  rw [zero_mul] at hn
  exact (hl t ⟨ht, hn⟩).not_gt htL
