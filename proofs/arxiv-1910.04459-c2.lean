import OMAStatements.S_arxiv_1910_04459_c2
import Mathlib.Init

open OMA.S_arxiv_1910_04459_c2

private theorem sorted (a b : Nat) : king (row a b) := by
  unfold king row
  rw [List.pairwise_append]
  refine ⟨by simp,by simp,?_⟩
  intro i hi j hj _
  exact (List.mem_replicate.mp hj).2

private theorem decompose (w : List Bool) (h : king w) : ∃ a b, w = row a b := by
  induction w with
  | nil => exact ⟨0,0,rfl⟩
  | cons i w ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp h
    obtain ⟨a,b,rfl⟩ := ih tail
    cases i with
    | false => exact ⟨a+1,b,by simp [row,List.replicate_succ]⟩
    | true =>
      cases a with
      | zero => exact ⟨0,b+1,by simp [row,List.replicate_succ]⟩
      | succ a =>
        have bad := head false (by simp [row,List.replicate_succ]) rfl
        contradiction

theorem OMA.solution : type_of% @OMA.S_arxiv_1910_04459_c2.main := by
  have c (a b : Nat) : (row a b).count false = a ∧ (row a b).count true = b := by
    simp [row,List.count_replicate]
  refine ⟨?_,?_,?_⟩
  · intro w
    constructor
    · intro h
      obtain ⟨a,b,rfl⟩ := decompose w h
      rw [(c a b).1,(c a b).2]
    · intro h
      rw [h]
      exact sorted _ _
  · intro n
    simp [lower,raiseOp,(c 0 n).1,(c n 0).2]
  · intro a b
    refine ⟨sorted a b,by simp [row],?_,?_,?_,?_⟩
    · simp [wt,(c a b).1,(c a b).2]
    · simp [lower,(c (a+1) b).1,(c (a+1) b).2]
    · simp [raiseOp,(c a (b+1)).1,(c a (b+1)).2]
    · simp only [wt,(c a (b+1)).1,(c a (b+1)).2,(c (a+1) b).1,(c (a+1) b).2]
      omega
