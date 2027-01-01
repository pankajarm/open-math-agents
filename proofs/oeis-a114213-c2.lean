import OMAStatements.S_oeis_a114213_c2
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.ModEq

open OMA.S_oeis_a114213_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a114213_c2.main := by
  have odd : ∀ a j : Nat, (2*a).choose (2*j+1) % 2 = 0 := by
    intro a j
    have h := congrArg (fun z : Nat => z%2) (Nat.choose_succ_right_eq (2*a) (2*j))
    rw [Nat.mul_mod, Nat.mul_mod ((2*a).choose (2*j))] at h
    rw [show (2*j+1)%2 = 1 by omega, show (2*a-2*j)%2 = 0 by omega] at h
    simpa using h
  have even : ∀ a j : Nat, Nat.ModEq 2 ((2*a).choose (2*j)) ((2*a+1).choose (2*j)) := by
    intro a j
    cases j with
    | zero => simp [Nat.ModEq]
    | succ j =>
      rw [show 2*(j+1) = 2*j+1+1 by omega, Nat.choose_succ_succ']
      unfold Nat.ModEq
      rw [Nat.add_mod, odd]
      simp
  have same : ∀ a b x y k : Nat,
      (∀ i, Nat.ModEq 2 (a.choose (2*i)) (x.choose (2*i))) →
      (∀ i, Nat.ModEq 2 (b.choose (2*i)) (y.choose (2*i))) →
      Nat.ModEq 2 (total a b k) (total x y k) := by
    intro a b x y k hx hy
    induction k with
    | zero => exact Nat.ModEq.refl _
    | succ k ih => exact ih.add ((hx _).mul (hy _))
  intro a b
  unfold t
  rw [show (2*b+1)/2 = (2*b)/2 by omega]
  exact ⟨same _ _ _ _ _ (even a) (fun _ => Nat.ModEq.refl _),
    same _ _ _ _ _ (fun _ => Nat.ModEq.refl _) (even b),
    same _ _ _ _ _ (even a) (even b)⟩
