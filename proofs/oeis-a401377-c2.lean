import OMAStatements.S_oeis_a401377_c2
import Mathlib.Init

open OMA.S_oeis_a401377_c2


private theorem third (b k : Nat) : geom b 2 ∣ geom b (3*k+2) := by
  induction k with
  | zero => exact Nat.dvd_refl _
  | succ k ih =>
    have e : geom b (3*(k+1)+2) = geom b 2 + b*(b*(b*geom b (3*k+2))) := by
      rw [show 3*(k+1)+2 = (3*k+2)+3 by omega]
      simp only [geom, Nat.mul_add, Nat.mul_one, Nat.add_assoc]
    rw [e]
    exact Nat.dvd_add (Nat.dvd_refl _)
      (Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_left_of_dvd ih _) _) _)

private theorem avoid (a b : Nat) :
    (¬7 ∣ 2^a * 3^b) ∧ (¬13 ∣ 2^a * 3^b) := by
  induction a with
  | zero =>
    rw [Nat.pow_zero,Nat.one_mul]
    induction b with
    | zero => decide
    | succ b ih =>
      rw [Nat.pow_succ]
      omega
  | succ a ih =>
    rw [Nat.pow_succ, Nat.mul_right_comm]
    omega

theorem OMA.solution : type_of% @OMA.S_oeis_a401377_c2.main := by
  intro k l
  dsimp only
  refine ⟨⟨2^(3*k+1) * 3^(3*l+1),?_⟩, ?_, ?_, ?_, ?_, avoid _ _⟩
  · rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul,
      show (3*k+1)*2 = 6*k+2 by omega, show (3*l+1)*2 = 6*l+2 by omega]
  · unfold prime
    decide
  · unfold prime
    decide
  · have h := third 2 (2*k)
    rw [show 3*(2*k)+2 = 6*k+2 by omega] at h
    exact Nat.dvd_mul_right_of_dvd h _
  · have h := third 3 (2*l)
    rw [show 3*(2*l)+2 = 6*l+2 by omega] at h
    exact Nat.dvd_mul_left_of_dvd h _
