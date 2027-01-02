import OMAStatements.S_mo_506273_c2
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.Basic

open OMA.S_mo_506273_c2

private theorem growth {d : ℕ} (i : Fin d) (b : Bool) (n : ℕ) :
    n ≤ weight i b (n + 1) := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have h : 1 ≤ step i b (n + 1) := by
      have h₁ : d ≤ (n + 1) * d := Nat.le_mul_of_pos_left d (Nat.succ_pos n)
      have h₂ : d ≤ (n + 1 + 1) * d := Nat.le_mul_of_pos_left d (Nat.succ_pos (n + 1))
      unfold step
      split <;> omega
    rw [weight]
    exact Nat.add_le_add ih h

theorem OMA.solution : type_of% @OMA.S_mo_506273_c2.main := by
  intro R _ d q c
  have ht : Solves q c (theta q c) := by
    constructor
    · intro i b
      simp [theta, weight]
    · intro i b n
      simp only [theta, weight, pow_add]
      ac_rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a
    constructor
    · intro ha
      funext i b n
      induction n with
      | zero => exact (ha.1 i b).trans (ht.1 i b).symm
      | succ n ih => rw [ha.2, ht.2, ih]
    · rintro rfl
      exact ht
  · intro S _ f i b n
    simp [theta]
  · intro N h i b n hn
    obtain _ | m := n
    · omega
    have he := Nat.le_trans (Nat.le_of_lt_succ hn) (growth i b m)
    unfold theta
    rw [← Nat.add_sub_of_le he, pow_add, h, zero_mul, zero_mul]
  · intro i b n
    match n with
    | 0 => simp [theta, weight]
    | 1 =>
      cases b
      · by_cases h : i.val = 0 <;> simp [theta, weight, step, h]
      · have h : d - i.val ≠ 0 := by omega
        simp [theta, weight, step, h]
    | n + 2 =>
      have h : weight i b (n + 2) ≠ 0 :=
        Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.succ_pos _) (growth i b (n+1)))
      simp [theta, h]
