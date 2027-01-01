import OMAStatements.S_oeis_a025060_c2
import Mathlib.Tactic.Ring

open OMA.S_oeis_a025060_c2

private theorem coprime (t u r : Int) (h : t = u*(2*r+1)+1) :
    bezout (-t) (t+1) ∧ bezout (-t) ((2*r+1)+t*(t+1)) ∧
      bezout (t+1) ((2*r+1)+t*(t+1)) := by
  refine ⟨⟨1,1,by ring⟩,⟨-(1+u*(t+1)),-u,?_⟩,⟨-r-(1+r*u)*t,1+r*u,?_⟩⟩
  · rw [h]
    ring
  · rw [h]
    ring

theorem OMA.solution : type_of% @OMA.S_oeis_a025060_c2.main := by
  intro z B hB
  let s := max B (-z) + 3
  have hs : B + 3 ≤ s ∧ -z + 3 ≤ s := by unfold s; omega
  let t := if z = 0 then s else (z*z)*s+1
  have ht : s ≤ t := by
    unfold t
    split
    · omega
    · next hz =>
      have hsq : 0 < z*z := by
        by_cases h : 0 < z
        · exact Int.mul_pos h h
        · exact Int.mul_pos_of_neg_of_neg (by omega) (by omega)
      have hmul := Int.mul_le_mul_of_nonneg_right (show 1 ≤ z*z by omega) (show 0 ≤ s by omega)
      rw [Int.one_mul] at hmul
      omega
  have hmul := Int.mul_le_mul_of_nonneg_left (show 2 ≤ t+1 by omega) (show 0 ≤ t by omega)
  rw [show t*2 = t+t by omega] at hmul
  refine ⟨-t,t+1,z+t*(t+1),by omega,by omega,by omega,by ring,?_⟩
  intro ho
  have hn : z ≠ 0 := by omega
  have hd : z = 2*(z/2)+1 := by omega
  have he : t = (z*s)*(2*(z/2)+1)+1 := by
    unfold t
    rw [if_neg hn,← hd]
    ring
  have hc := coprime t (z*s) (z/2) he
  rw [← hd] at hc
  exact hc
