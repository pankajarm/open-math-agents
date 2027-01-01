import OMAStatements.S_oeis_a147804_c2
import Mathlib.Data.Nat.Prime.Defs

open OMA.S_oeis_a147804_c2

private theorem stable (x i : Nat) (hx : 0 < x) (hi : x ≤ i) :
    through x i = rad x := by
  induction i with
  | zero => omega
  | succ i ih =>
    by_cases he : x = i+1
    · subst x; rfl
    have hd : ¬(i+1 ∣ x) := fun h => he (by have := Nat.le_of_dvd hx h; omega)
    rw [through, if_neg (fun h => hd h.2), Nat.one_mul, ih (by omega)]

private theorem primePower (p n : Nat) (hp : Nat.Prime p) (hd : p ∣ 7^n) :
    p = 7 := by
  induction n with
  | zero => exact False.elim (hp.not_dvd_one hd)
  | succ n ih =>
    rw [Nat.pow_succ, hp.dvd_mul] at hd
    rcases hd with h|h
    · exact ih h
    have := (show Nat.Prime 7 by decide).eq_one_or_self_of_dvd _ h
    have := hp.ne_one
    omega

private theorem gain (x n i : Nat) (hx : ¬7 ∣ x) (hn : 7 ∣ 7^n) :
    through (x*7^n) i = (if 7 ≤ i then 7 else 1) * through x i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [through, through, ih]
    by_cases he : i+1 = 7
    · have hd := Nat.dvd_mul_left_of_dvd hn x
      have hi : i = 6 := by omega
      subst i
      have hp : Nat.Prime 7 := by decide
      simp [hp,hx,hd]
    have hiff : (Nat.Prime (i+1) ∧ i+1 ∣ x*7^n) ↔ (Nat.Prime (i+1) ∧ i+1 ∣ x) := by
      constructor
      · rintro ⟨hp,hd⟩
        rcases hp.dvd_mul.mp hd with h|h
        · exact ⟨hp,h⟩
        · exact False.elim (he (primePower _ _ hp h))
      · exact fun h => ⟨h.1,Nat.dvd_mul_right_of_dvd h.2 _⟩
    simp only [hiff,show 7 ≤ i+1 ↔ 7 ≤ i by omega]
    ac_rfl

theorem OMA.solution : type_of% @OMA.S_oeis_a147804_c2.main := by
  intro n m hn hm hl hc
  have h7 : 7 ∣ 7^n := by
    cases n with
    | zero => omega
    | succ k => rw [Nat.pow_succ]; exact Nat.dvd_mul_left _ _
  have hn7 : ¬7 ∣ m := by
    intro h
    have := hc.gcd_eq_one
    rw [Nat.gcd_eq_right h] at this
    contradiction
  have hd : ¬7 ∣ 7^n-m := by omega
  have hx : ¬7 ∣ m*(7^n-m) := by
    rw [(show Nat.Prime 7 by decide).dvd_mul]
    exact fun h => h.elim hn7 hd
  constructor
  · have h := (hc.pow_right n).gcd_eq_one
    unfold Nat.Coprime
    rw [← Nat.gcd_add_self_right, Nat.sub_add_cancel (by omega), h]
  · let x := m*(7^n-m)
    have xp : 0 < x := Nat.mul_pos hm (by omega)
    have np := Nat.pow_pos (show 0 < 7 by decide) (n := n)
    have hle := Nat.le_mul_of_pos_right x np
    have hl7 := Nat.le_of_dvd (Nat.mul_pos xp np) (Nat.dvd_mul_left_of_dvd h7 x)
    change through (x*7^n) (x*7^n) = 7 * rad x
    rw [gain x n _ hx h7,if_pos hl7,stable x _ xp hle]
