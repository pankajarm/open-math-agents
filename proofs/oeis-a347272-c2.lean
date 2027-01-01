import OMAStatements.S_oeis_a347272_c2
import Mathlib.Init

open OMA.S_oeis_a347272_c2

private theorem compose (x i j : Nat) : run x (i+j) = run (run x i) j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Nat.add_succ,run,run,ih]

private theorem halve (x k : Nat) : run (2^k*x) k = x := by
  induction k with
  | zero => simp [run]
  | succ k ih =>
    rw [Nat.pow_succ,Nat.mul_comm (2^k),Nat.mul_assoc,Nat.add_comm k 1,compose]
    have he (y : Nat) : run (2*y) 1 = y := by
      simp [run,step]
    rw [he,ih]

private theorem stable (t : Nat) : cycle (run 1 t) := by
  induction t with
  | zero => exact Or.inl rfl
  | succ t ih =>
    rw [run]
    rcases ih with h | h | h <;> rw [h] <;> unfold cycle <;> decide

private theorem powBound (k : Nat) : k+1 ≤ 2^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ]
    omega

theorem OMA.solution : type_of% @OMA.S_oeis_a347272_c2.main := by
  constructor
  · intro k
    have h := powBound k
    have hh := halve 1 k
    rw [Nat.mul_one] at hh
    unfold diagonal
    rw [Nat.sub_add_cancel (by omega : 1 ≤ 2^k),
      show 2^k-1 = k + (2^k-1-k) by omega, compose, hh]
    exact stable _
  · intro h m hm
    have hc := h (128*m-1) (by omega)
    have hh : run (128*m) 7 = m := halve m 7
    unfold diagonal at hc
    rw [Nat.sub_add_cancel (by omega : 1 ≤ 128*m),
      show 128*m-1 = 7+(128*m-8) by omega, compose, hh] at hc
    rcases hc with e | e | e
    · exact ⟨128*m-8,by omega,e⟩
    · exact ⟨(128*m-8)+1,by omega,by rw [compose,e] <;> rfl⟩
    · exact ⟨(128*m-8)+2,by omega,by rw [compose,e] <;> rfl⟩
