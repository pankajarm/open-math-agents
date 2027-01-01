import OMAStatements.S_oeis_a053829_c2
import Mathlib.Init

open OMA.S_oeis_a053829_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a053829_c2.main := by
  have decomp (j : Nat) : ds j = j%8 + ds (j/8) := by
    cases j with
    | zero => simp [ds]
    | succ j => rw [ds]
  have one : ∀ j, ds (1+j) ≤ 1+ds j ∧ (ds (1+j) = 1+ds j ↔ j%8 < 7) := by
    intro j
    induction j using Nat.strongRecOn with
    | ind j ih =>
      rw [decomp (1+j), decomp j]
      by_cases h : j%8 < 7
      · rw [show (1+j)/8=j/8 by omega]
        omega
      have b := (ih (j/8) (by omega)).1
      rw [show (1+j)/8=1+j/8 by omega]
      omega
  have col : ∀ k j : Nat, ds (8^k+j) = 1+ds j ↔ j/8^k%8 < 7 := by
    intro k
    induction k with
    | zero =>
      intro j
      simpa using (one j).2
    | succ k ih =>
      intro j
      rw [Nat.pow_succ, decomp (8^k*8+j), decomp j]
      rw [show (8^k*8+j)%8=j%8 by omega, show (8^k*8+j)/8=8^k+j/8 by omega]
      rw [Nat.mul_comm (8^k) 8, ← Nat.div_div_eq_div_mul]
      have h := ih (j/8)
      omega
  refine ⟨col, ?_⟩
  intro k
  have pos : 0 < (8:Nat)^k := Nat.pow_pos (by decide)
  constructor
  · intro j hj
    have h : j/8^k < 7 := (Nat.div_lt_iff_lt_mul pos).mpr hj
    apply (col k j).mpr
    rw [Nat.mod_eq_of_lt (show j/8^k < 8 by omega)]
    exact h
  intro h
  have b := (col k (7*8^k)).mp h
  rw [Nat.mul_div_cancel _ pos] at b
  omega
