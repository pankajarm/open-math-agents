import OMAStatements.S_oeis_a213687_c2
import Mathlib.Init

open OMA.S_oeis_a213687_c2

private theorem legs (t : Nat) : Nat.Coprime (2*t*(t+1)) (2*t+1) := by
  let a := 2*t*(t+1)
  let b := 2*t+1
  have he : b*b = 2*a+1 := by unfold a b; grind
  have ha := Nat.dvd_mul_left_of_dvd (Nat.gcd_dvd_left a b) 2
  have hb := Nat.dvd_mul_left_of_dvd (Nat.gcd_dvd_right a b) b
  rw [he] at hb
  exact Nat.eq_one_of_dvd_one ((Nat.dvd_add_iff_right ha).mpr hb)

theorem OMA.solution : type_of% @OMA.S_oeis_a213687_c2.main := by
  intro k t
  have hp : 0 < p k t := by unfold p; omega
  have hx : 0 < x k t := Nat.mul_pos (Nat.mul_pos (by decide) hp) (by omega)
  have hz : z k t = x k t + x k t * (2*t) := by unfold z x; grind
  refine ⟨hp,Nat.mul_pos (by omega) (by omega),?_,by omega,?_,?_,by grind,legs t⟩
  · unfold x y
    rw [Nat.mul_comm (1+k)]
    exact Nat.mul_lt_mul_of_pos_right (by unfold p; omega) (by omega)
  · constructor
    · intro he
      by_cases ht : t = 0
      · exact ht
      · have h := Nat.mul_pos hx (show 0 < 2*t by omega)
        omega
    · intro he
      rw [hz,he]
      simp
  · unfold x y z p
    grind
