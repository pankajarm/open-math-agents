import OMAStatements.S_mo_359296_c2
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Algebra.Order.Group.Nat
import Mathlib.Tactic.NormNum

open OMA.S_mo_359296_c2

theorem OMA.solution : type_of% @OMA.S_mo_359296_c2.main := by
  intro p hp
  have keep (n : ℕ) (hn : 1 ≤ n) (hb : n ≤ 2) : retained p n := by
    intro t
    by_cases ht : t = 0
    · rw [ht, pow_zero]
      omega
    have h : p^1 ≤ p^t := Nat.pow_le_pow_right (by omega) (by omega)
    rw [pow_one] at h
    omega
  refine ⟨keep 1 (by decide) (by decide), keep 2 (by decide) (by decide), ?_⟩
  intro R _ aug s line D others hmul hline hothers A B _ _ pull deg c N T hadj hN hT
  have zeroT : T = 0 := by
    exact add_right_cancel (hadj.trans (hN.symm.trans (zero_add N).symm))
  have zeroD : s D = 0 := by rw [hT, zeroT, map_zero]
  refine ⟨zeroT, zeroD, ?_⟩
  have hone : s 1 = 0 := by
    have e := hmul 1 1
    rw [one_mul, map_one aug, one_mul, mul_one] at e
    omega
  intro h
  have zeroS : s line = 0 := by
    clear hline
    induction h using Subring.closure_induction with
    | mem x hx =>
      rcases Set.mem_insert_iff.mp hx with rfl | hx
      · exact zeroD
      · exact hothers _ hx
    | zero => exact map_zero s
    | one => exact hone
    | add _ _ _ _ hx hy => rw [map_add, hx, hy, zero_add]
    | neg _ _ hx => rw [map_neg, hx, neg_zero]
    | mul _ _ _ _ hx hy => rw [hmul, hx, hy, mul_zero, zero_mul, zero_add]
  omega
