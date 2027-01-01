import OMAStatements.S_oeis_a133058_c2
import Mathlib.Init

open OMA.S_oeis_a133058_c2

private theorem four (u : Nat → Nat) (hu : follows u) (m : Nat)
    (hm : 0 < m) (he : 2 ∣ m) (h : u m = 1) : block u m ∧ u (m+4) = 1 := by
  have h₁ : u (m+1) = m+3 := by
    rw [hu m hm,h,step,if_pos (Nat.gcd_one_left _)]
    omega
  have g : Nat.gcd (m+3) (m+2) = 1 := by
    rw [show m+3 = 1+(m+2) by omega,Nat.gcd_add_self_left,Nat.gcd_one_left]
  have h₂ : u (m+2) = 2*(m+3) := by
    rw [hu (m+1) (by omega),h₁,step,if_pos g]
    omega
  have h₃ : u (m+3) = 2 := by
    rw [hu (m+2) (by omega),h₂]
    simp only [step,Nat.gcd_mul_left_left,if_neg (by omega : m+3 ≠ 1)]
    exact Nat.mul_div_cancel _ (by omega)
  refine ⟨⟨h,h₁,h₂,h₃⟩,?_⟩
  rw [hu (m+3) (by omega),h₃]
  simp only [step,Nat.gcd_eq_left (by omega : 2 ∣ m+4)]
  split <;> omega

private theorem descend (u : Nat → Nat) (hu : follows u) (i k : Nat)
    (hi : 0 < i) (h : u i = segment i k) : u (i+k) = 1 := by
  induction k generalizing i with
  | zero => exact h
  | succ k ih =>
    have hnext : u (i+1) = segment (i+1) k := by
      rw [hu i hi,h,segment]
      simp only [step,Nat.gcd_mul_right_left,if_neg (by omega : i+1 ≠ 1)]
      exact Nat.mul_div_cancel_left _ (by omega)
    rw [show i+k.succ = i+1+k by omega]
    exact ih _ (by omega) hnext

theorem OMA.solution : type_of% @OMA.S_oeis_a133058_c2.main := by
  have periodic (u : Nat → Nat) (hu : follows u) (m : Nat) (hm : 0 < m)
      (he : 2 ∣ m) (h : u m = 1) (t : Nat) : block u (m+4*t) := by
    have val : u (m+4*t) = 1 := by
      induction t with
      | zero => simpa using h
      | succ t ih =>
        rw [Nat.mul_succ,← Nat.add_assoc]
        exact (four u hu _ (by omega) (by omega) ih).2
    exact (four u hu _ (by omega) (by omega) val).1
  refine ⟨periodic, ?_, periodic a ?_ 638 (by decide) (by decide) ?_⟩
  · intro u hu m hm he h
    have h₁ := descend u hu 1 (m-1) (by decide) h
    rw [show 1+(m-1)=m by omega] at h₁
    exact periodic u hu m (by omega) he h₁
  · intro n hn
    rw [a,if_neg (by omega : n ≠ 0)]
  · decide +kernel
