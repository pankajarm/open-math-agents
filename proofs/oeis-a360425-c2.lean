import OMAStatements.S_oeis_a360425_c2
import Mathlib.Data.Nat.Find

open OMA.S_oeis_a360425_c2


private theorem bound (m t : Nat) :
    2 * sumGcd m t + t ≤ sumGcd (2*m) (2*t) := by
  induction t with
  | zero => simp [sumGcd]
  | succ t ih =>
    rw [show 2*(t+1) = 2*t+2 by omega, sumGcd, sumGcd, sumGcd]
    have ev : Nat.gcd (2*t+1+1) (2*m) = 2*Nat.gcd (t+1) m := by
      rw [show 2*t+1+1 = 2*(t+1) by omega,Nat.gcd_mul_left]
    have odd := Nat.gcd_pos_of_pos_left (2*m) (by omega : 0 < 2*t+1)
    omega

theorem OMA.solution : type_of% @OMA.S_oeis_a360425_c2.main := by
  have twice (m : Nat) : 2 * pillai m + m ≤ pillai (2*m) := bound m m
  refine ⟨twice, ⟨by decide, fun i h l => by omega⟩, ?_⟩
  rintro m ⟨hm,old⟩
  have ex : ∃ n : Nat, m < n ∧ pillai m < pillai n :=
    ⟨2*m, by omega, by have := twice m; omega⟩
  let n := Nat.find ex
  have spec : m < n ∧ pillai m < pillai n := Nat.find_spec ex
  have mid (i : Nat) (l : m < i) (h : i < n) : pillai i ≤ pillai m := by
    have e := Nat.find_min ex h
    omega
  refine ⟨n, ⟨by omega, ?_⟩, spec.1, Nat.find_min' ex ⟨by omega, by have := twice m; omega⟩, ?_⟩
  · intro i hi hin
    by_cases h : i < m
    · have := old i hi h
      omega
    by_cases e : i = m
    · subst i
      exact spec.2
    · have := mid i (by omega) hin
      omega
  · intro i h l r
    have := r.2 m hm h
    have := mid i h l
    omega
