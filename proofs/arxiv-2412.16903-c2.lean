import OMAStatements.S_arxiv_2412_16903_c2
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Abel

open OMA.S_arxiv_2412_16903_c2

open Function

theorem OMA.solution : type_of% @OMA.S_arxiv_2412_16903_c2.main := by
  intro K V _ _ _ m p B nil
  let A := fun x : V => x + B x
  have commute (x : V) : A (B x) = B (A x) := by simp [A]
  have inj (n : ℕ) (x y : V) (hn : (B : V → V)^[n] x = (B : V → V)^[n] y)
      (h : A x = A y) : x = y := by
    induction n generalizing x y with
    | zero => exact hn
    | succ n ih =>
      have e : B x = B y := ih _ _ hn (by rw [commute,commute,h])
      unfold A at h
      rw [e] at h
      exact add_right_cancel h
  have onto (n : ℕ) (x : V) (hn : (B : V → V)^[n] x = 0) : ∃ y, A y = x := by
    induction n generalizing x with
    | zero =>
      change x = 0 at hn
      exact ⟨0,by simp [A,hn]⟩
    | succ n ih =>
      obtain ⟨y,hy⟩ := ih (B x) hn
      refine ⟨x-y,?_⟩
      unfold A at *
      rw [map_sub,←hy]
      abel
  have bij : Bijective A :=
    ⟨fun {x y} => inj p x y ((nil x).trans (nil y).symm),fun x => onto p x (nil x)⟩
  let T (v : Fin m → V) (i : Fin m) := A^[i.val] (v i)
  have add (n : ℕ) (x y : V) : A^[n] (x+y) = A^[n] x + A^[n] y := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [iterate_succ_apply',iterate_succ_apply',iterate_succ_apply',ih]
      unfold A
      rw [map_add]
      abel
  have com (n : ℕ) (x : V) : A^[n] (B x) = B (A^[n] x) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [iterate_succ_apply',iterate_succ_apply',ih,commute]
  refine ⟨T,⟨?_,?_⟩,?_,?_,fun _ _ => rfl,?_⟩
  · intro u v eq
    funext i
    exact (bij.iterate i.val).1 (congrFun eq i)
  · intro v
    have h (i : Fin m) : ∃ w, A^[i.val] w = v i := (bij.iterate i.val).2 _
    exact ⟨fun i => Classical.choose (h i),funext fun i => Classical.choose_spec (h i)⟩
  · intro u v
    funext i
    exact add i.val (u i) (v i)
  · intro c u
    funext i
    have smul (n : ℕ) (x : V) : A^[n] (c • x) = c • (A^[n] x) := by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [iterate_succ_apply',iterate_succ_apply',ih]
        simp [A,smul_add]
    exact smul i.val (u i)
  · intro v i
    change A^[i.val] (B (v i) + back v i) = _
    rw [add,com]
    apply congrArg (fun x => B (T v i) + x)
    unfold back
    split
    · rename_i h
      have prev (x : V) : A^[i.val] x = A (A^[i.val-1] x) := by
        rw [← iterate_succ_apply' A (i.val-1) x,show (i.val-1).succ = i.val by omega]
      exact prev _
    · simp [iterate_fixed (show A 0 = 0 by simp [A])]
