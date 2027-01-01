import OMAStatements.S_oeis_a361129_c2
import Mathlib.Data.Nat.Prime.Defs

open OMA.S_oeis_a361129_c2


private theorem oddMul (p x : Nat) (h : p % 2 = 1) :
    p*x % 2 = x % 2 := by
  rw [Nat.mul_mod,h,Nat.one_mul,Nat.mod_mod]

theorem OMA.solution : type_of% @OMA.S_oeis_a361129_c2.main := by
  intro a c ps hp
  induction ps with
  | nil => simp [prod,middle]
  | cons p ps ih =>
    have prime := hp p (by simp)
    have step := ih (fun q hq => hp q (List.mem_cons_of_mem _ hq))
    rw [middle,prod]
    by_cases even : 2 ∣ p
    · have ep := (Nat.prime_dvd_prime_iff_eq Nat.prime_two prime).mp even
      subst p
      split
      · rename_i h
        omega
      · rename_i h
        omega
    · have odd : p % 2 = 1 := by omega
      rw [oddMul _ _ odd]
      split
      · exact step
      · rw [oddMul _ _ odd]
        exact step
