import OMAStatements.S_oeis_a053824_c2
import Mathlib.Init

open OMA.S_oeis_a053824_c2

private theorem splitOne (n : Nat) : digitSum n = digitSum (n/5) + n%5 := by
  by_cases h : n = 0
  · subst n
    simp
  · rw [digitSum,if_neg h]

private theorem residue (n : Nat) : (digitSum n + 4*oddPositions n)%8 = n%8 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n = 0
    · subst n
      decide +kernel
    have he := ih (n/25) (by omega)
    rw [splitOne n,splitOne (n/5),Nat.div_div_eq_div_mul,
      show 5*5 = 25 by decide,oddPositions,if_neg h]
    have hh : n/5/5 = n/25 := Nat.div_div_eq_div_mul n 5 5
    have h₁ : digitSum (n/25) + n / 5 % 5 + n % 5 + 4 * (oddPositions (n/25) + n / 5 % 5) =
        (digitSum (n/25) + 4*oddPositions (n/25)) + (5*(n/5%5) + n%5) := by omega
    have h₂ : n/25 + (5*(n/5%5) + n%5) + 8*(3*(n/25)) = n := by omega
    rw [h₁,Nat.add_mod,he,← Nat.add_mod]
    exact (Nat.add_mul_mod_self_left _ _ _).symm.trans (congrArg (fun m => m%8) h₂)

theorem OMA.solution : type_of% @OMA.S_oeis_a053824_c2.main := by
  refine ⟨residue,?_,?_,by decide +kernel,by decide +kernel⟩
  · intro i
    have he := residue (2^i)
    by_cases h : 2 ≤ i
    · have hd : 4 ∣ 2^i := Nat.pow_dvd_pow 2 h
      omega
    · have hx : i = 0 ∨ i = 1 := by omega
      rcases hx with rfl|rfl <;> decide +kernel
  · intro i hi
    have he := residue (2^i)
    have hd : 8 ∣ 2^i := Nat.pow_dvd_pow 2 hi
    omega
