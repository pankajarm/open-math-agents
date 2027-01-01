import OMAStatements.S_oeis_a386314_c2
import Mathlib.Init

open OMA.S_oeis_a386314_c2

private theorem first (t : Nat) (ht : t % 3 ≠ 0) : ∃ p, pre p t := by
  have h : ∃ p e : Nat, p % 2 = 1 ∧ 0 < e ∧ 3*p + 1 = 2^e*t := by
    by_cases he : t % 3 = 1
    · refine ⟨(4*t-1)/3, 2, ?_, by decide, ?_⟩ <;> (try simp only [show 2^2 = (4:Nat) by decide]) <;> omega
    · refine ⟨(2*t-1)/3, 1, ?_, by decide, ?_⟩ <;> (try simp only [Nat.pow_one]) <;> omega
  obtain ⟨p,e,hp,he,h⟩ := h
  by_cases hz : p % 3 = 0
  · refine ⟨4*p+1, ⟨by omega, by omega⟩, e+2, by omega, ?_⟩
    rw [Nat.pow_add, Nat.mul_comm (2^e), Nat.mul_assoc, ← h]
    change 3*(4*p+1)+1 = 4*(3*p+1)
    omega
  · exact ⟨p, ⟨hp,hz⟩, e, he, h⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a386314_c2.main := by
  intro t _
  constructor
  · intro ht n
    induction n with
    | zero =>
      obtain ⟨p,hp⟩ := first t ht
      have ho := hp.1.1
      exact ⟨p, by omega, hp⟩
    | succ n ih =>
      obtain ⟨p,hp,⟨_,hz⟩,e,he,h⟩ := ih
      refine ⟨64*p+21, by omega, ⟨by omega, by omega⟩, e+6, by omega, ?_⟩
      rw [Nat.pow_add, Nat.mul_comm (2^e), Nat.mul_assoc, ← h]
      change 3*(64*p+21)+1 = 64*(3*p+1)
      omega
  · intro h hz
    obtain ⟨p,_,_,e,_,he⟩ := h 0
    have hdiv : 3 ∣ 2^e*t := Nat.dvd_mul_left_of_dvd (Nat.dvd_of_mod_eq_zero hz) _
    rw [← he] at hdiv
    omega
