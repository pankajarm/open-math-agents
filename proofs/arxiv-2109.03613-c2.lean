import OMAStatements.S_arxiv_2109_03613_c2
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open OMA.S_arxiv_2109_03613_c2

private theorem explicit (A B : ℝ) :
    solves (affine A (B-A)) (affine B (B-A)) := by
  intro n
  match n with
  | 0 => simp [dt,affine]; ring
  | 1 => simp [dt,affine] <;> ring
  | _+2 => simp [dt,affine]

theorem OMA.solution : type_of% @OMA.S_arxiv_2109_03613_c2.main := by
  intro A B
  constructor
  · intro p q
    constructor
    · rintro ⟨hA,hB,h⟩
      have eq (n : ℕ) : p n = affine A (B-A) n ∧ q n = affine B (B-A) n := by
        induction n with
        | zero => exact ⟨hA,hB⟩
        | succ n ih =>
          have step := h n
          have sol := explicit A B n
          unfold dt at step sol
          rw [ih.1,ih.2] at step
          have pos : 0 < (n:ℝ)+1 := by linarith [Nat.cast_nonneg (α:=ℝ) n]
          constructor
          · apply mul_left_cancel₀ pos.ne'
            linarith only [step.1,sol.1]
          · apply mul_left_cancel₀ pos.ne'
            linarith only [step.2,sol.2]
      exact ⟨funext fun n => (eq n).1,funext fun n => (eq n).2⟩
    · rintro ⟨rfl,rfl⟩
      exact ⟨rfl,rfl,explicit A B⟩
  · intro t E s c
    dsimp only
    refine ⟨?_,?_,?_,?_,?_⟩ <;> ring
