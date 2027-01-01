import OMAStatements.S_oeis_a192636_c2
import Mathlib.Init

open OMA.S_oeis_a192636_c2

private theorem sq (m : Nat) (hm : 0 < m) : powerful (m^2) := by
  rw [Nat.pow_two]
  refine ⟨Nat.mul_pos hm hm,?_⟩
  intro p hp hd
  have h : p ∣ m := (hp.2 m m hd).elim id id
  exact Nat.mul_dvd_mul h h

private theorem eight (m : Nat) (hm : 0 < m) : powerful (8*m^2) := by
  refine ⟨Nat.mul_pos (by decide) (sq m hm).1,?_⟩
  intro p hp hd
  rcases hp.2 8 _ hd with h | h
  · have ht : p ∣ 2 := by
      rcases hp.2 2 4 h with h | h
      · exact h
      · exact (hp.2 2 2 h).elim id id
    have h₄ := Nat.mul_dvd_mul ht ht
    exact Nat.dvd_trans h₄ (Nat.dvd_mul_right_of_dvd (by decide : 2*2 ∣ 8) _)
  · exact Nat.dvd_mul_left_of_dvd ((sq m hm).2 p hp h) _

private theorem irrational (a b : Nat) (ha : 0 < a) (hb : 0 < b) :
    2*a^2 ≠ b^2 := by
  induction b using Nat.strongRecOn generalizing a with
  | ind b ih =>
    intro e
    have he : b%2 = 0 := by
      have h : b^2 % 2 = 0 := by omega
      rw [Nat.pow_two, Nat.mul_mod] at h
      rcases (show b%2 = 0 ∨ b%2 = 1 by omega) with h₁ | h₁
      · exact h₁
      · rw [h₁] at h
        contradiction
    have hu : b = 2*(b/2) := by omega
    have hd : 2*(b/2)^2 = a^2 := by
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
      rw [e]
      grind
    exact ih a (by
      apply Nat.lt_of_not_ge
      intro h
      have := Nat.pow_le_pow_left h 2
      have hpos : 0 < b^2 := by rw [Nat.pow_two]; exact Nat.mul_pos hb hb
      omega) (b/2) (by omega) ha hd

theorem OMA.solution : type_of% @OMA.S_oeis_a192636_c2.main := by
  constructor
  · intro m hm
    have h₂ := sq (2*m) (by omega)
    refine ⟨⟨eight m hm, (2*m)^2, (2*m)^2, h₂,h₂, by grind⟩,
      ⟨?_,8*m^2,m^2,eight m hm,sq m hm,by grind⟩⟩
    rw [show 9*m^2 = (3*m)^2 by grind]
    exact sq _ (by omega)
  · intro m n hm hn he
    apply irrational (2*m) (3*n) (by omega) (by omega)
    grind
