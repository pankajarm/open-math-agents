import OMAStatements.S_mo_444936_c2
import Mathlib.Algebra.Group.Basic
import Mathlib.Tactic.Abel

open OMA.S_mo_444936_c2

variable {A : Type} [AddCommGroup A]

private theorem zeroDelta (w : List Nat) :
    delta (fun _ => (0:A)) w = 0 := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    cases w with
    | nil => rfl
    | cons y t => rw [delta, ih, sub_zero]

private theorem homotopy (f : List Nat → A) (x y : Nat) (t : List Nat) :
    delta (primitive f) (x :: y :: t) + primitive (delta f) (x :: y :: t) =
      f (x :: y :: t) := by
  cases x with
  | zero =>
    rw [delta, Nat.zero_add]
    change f (0 :: y :: t) - delta (fun _ => (0:A)) (y :: t) + 0 = _
    rw [zeroDelta, sub_zero, add_zero]
  | succ x =>
    rw [delta, primitive, primitive, delta, Nat.zero_add, delta]
    rw [show x+1+y = x+y+1 by omega]
    simp only [primitive]
    abel

theorem OMA.solution : type_of% @OMA.S_mo_444936_c2.main := by
  intro A _ f
  refine ⟨homotopy f, ?_, ?_⟩
  · intro n hn cocycle
    refine ⟨primitive f, ?_⟩
    intro w hw
    match w with
    | [] | [_] => simp at hw; omega
    | x :: y :: t =>
      have h := homotopy f x y t
      have z : primitive (delta f) (x :: y :: t) = 0 := by
        cases x with
        | zero => rfl
        | succ a =>
          rw [primitive]
          apply cocycle
          simp at hw ⊢
          omega
      rwa [z, add_zero] at h
  · intro h
    refine ⟨fun i => f [0,i-1], ?_⟩
    intro x y
    cases x with
    | zero => simp
    | succ x =>
      have e := h 0 x y
      simpa [Nat.add_right_comm] using e
