import OMAStatements.S_oeis_a350142_c2
import Mathlib.Init

open OMA.S_oeis_a350142_c2

private theorem oddExcluded (k j : Nat) (hj : 0 < j) : ¬(2*j+1) ∣ 2^k := by
  have hc : Nat.Coprime (2*j+1) 2 := by
    unfold Nat.Coprime
    rw [Nat.gcd_mul_left_add_left]
    decide
  intro hd
  have he := (hc.pow_right k).gcd_eq_one
  rw [Nat.gcd_eq_left hd] at he
  omega

private theorem paired (k j : Nat) : count (2^(k+1)) (2*j+1) = count (2^k) j + 1 := by
  induction j with
  | zero => simp [count]
  | succ j ih =>
    have he : 2*(j+1) ∣ 2^(k+1) ↔ j+1 ∣ 2^k := by
      rw [Nat.pow_succ, Nat.mul_comm (2^k)]
      exact ⟨Nat.dvd_of_mul_dvd_mul_left (by decide),Nat.mul_dvd_mul_left 2⟩
    rw [count, if_neg (oddExcluded _ _ (by omega)), Nat.add_zero]
    have hc : count (2^(k+1)) (2*(j+1)) = count (2^(k+1)) (2*j+1) +
        if 2*(j+1) ∣ 2^(k+1) then 1 else 0 := by
      rw [show 2*(j+1) = 2*j+1+1 by omega,count]
    rw [hc, ih]
    change _ = (count (2^k) j + (if j+1 ∣ 2^k then 1 else 0)) + 1
    simp only [he]
    omega

private theorem powerCount (k : Nat) : tau (2^k) = k+1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold tau at *
    have h := paired k (2^k)
    rw [count, if_neg (oddExcluded _ _ (Nat.pow_pos (by decide))), Nat.add_zero, ih] at h
    rw [show 2^(k+1) = 2*2^k by rw [Nat.pow_succ,Nat.mul_comm]] at h ⊢
    exact h

theorem OMA.solution : type_of% @OMA.S_oeis_a350142_c2.main := by
  intro k
  refine ⟨powerCount k,?_⟩
  simp [powerCount]
