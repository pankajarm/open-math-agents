import OMAStatements.S_oeis_a008934_c2
import Mathlib.Init

open OMA.S_oeis_a008934_c2

private theorem forward (p s : Nat) (h : p = s+1) (w : List Nat) (hw : chain p w) :
    increments s (diffs p w) ∧ (diffs p w).length = w.length ∧
      recover p (diffs p w) = w := by
  induction w generalizing p s with
  | nil => exact ⟨trivial,rfl,rfl⟩
  | cons x w ih =>
    obtain ⟨ha,hb,hc⟩ := hw
    obtain ⟨hd,hl,he⟩ := ih x (s+(x-p)) (by omega) hc
    rw [diffs,increments,recover,Nat.add_sub_of_le (Nat.le_of_lt ha)]
    refine ⟨⟨by omega,by omega,hd⟩,?_,?_⟩
    · rw [List.length_cons,List.length_cons,hl]
    · rw [he]

private theorem backward (p s : Nat) (h : p = s+1) (u : List Nat) (hu : increments s u) :
    chain p (recover p u) ∧ (recover p u).length = u.length ∧
      diffs p (recover p u) = u := by
  induction u generalizing p s with
  | nil => exact ⟨trivial,rfl,rfl⟩
  | cons x u ih =>
    obtain ⟨ha,hb,hc⟩ := hu
    obtain ⟨hd,hl,he⟩ := ih (p+x) (s+x) (by omega) hc
    rw [recover,chain,diffs,Nat.add_sub_cancel_left]
    refine ⟨⟨by omega,by omega,hd⟩,?_,?_⟩
    · rw [List.length_cons,List.length_cons,hl]
    · rw [he]

theorem OMA.solution : type_of% @OMA.S_oeis_a008934_c2.main := by
  exact ⟨forward 1 0 rfl,backward 1 0 rfl⟩
