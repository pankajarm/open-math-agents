import OMAStatements.S_oeis_a190846_c2
import Mathlib.Init

open OMA.S_oeis_a190846_c2

private theorem largest (b : Nat) :
    rounded b (b*(b+1)) = b := by
  unfold rounded
  have hp : 0 < 2*(b+1) := by omega
  apply Nat.le_antisymm
  · apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul hp]
    rw [show (b+1)*(2*(b+1)) = 2*(b*(b+1))+2*(b+1) by grind]
    omega
  · rw [Nat.le_div_iff_mul_le hp]
    rw [show b*(2*(b+1)) = 2*(b*(b+1)) by grind]
    omega

theorem OMA.solution : type_of% @OMA.S_oeis_a190846_c2.main := by
  intro b r hb hr
  have hp : 0 < b*(b+1) := Nat.mul_pos (by omega) (by omega)
  have small (h : ¬squarefree (b*(b+1))) : 2*rounded b r ≤ b+1 := by
    obtain ⟨k,hk⟩ := hr.1
    have hn : k ≠ 1 := by
      rintro rfl
      rw [Nat.mul_one] at hk
      exact h (hk.symm ▸ hr.2.1)
    have hk2 : 2 ≤ k := by
      by_cases h0 : k = 0
      · rw [h0,Nat.mul_zero] at hk
        omega
      · omega
    have hd := Nat.mul_le_mul_left r hk2
    rw [Nat.mul_comm r 2, ← hk] at hd
    have hl : rounded b r*(2*(b+1)) ≤ 2*r+(b+1) :=
      (Nat.le_div_iff_mul_le (by omega : 0 < 2*(b+1))).mp (Nat.le_refl _)
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < b+1)
    rw [show 2*rounded b r*(b+1) = rounded b r*(2*(b+1)) by grind,
      Nat.succ_mul b (b+1)]
    omega
  refine ⟨⟨?_,?_⟩,small,?_⟩
  · intro h
    apply Classical.byContradiction
    intro hn
    have := small hn
    omega
  · intro hs
    have he := Nat.le_antisymm (Nat.le_of_dvd hp hr.1)
      (hr.2.2 _ (Nat.dvd_refl _) hs)
    rw [he]
    exact largest _
  · unfold rounded
    rw [show ∀ k : Nat, k = 0 ↔ k < 1 from fun k => by omega,
      Nat.div_lt_iff_lt_mul (by omega : 0 < 2*(b+1))]
    omega
