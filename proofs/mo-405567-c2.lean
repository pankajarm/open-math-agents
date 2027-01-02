import OMAStatements.S_mo_405567_c2
import Mathlib.Data.Set.Basic
import Mathlib.Logic.Equiv.Basic

open OMA.S_mo_405567_c2

private theorem next_vertex {Y : Type} (j : Nat ≃ Y) (n : Nat) :
    step (forth j ray) (j n) (j (n+1)) = j (n+2) := by
  have h : ∃! z, forth j ray (j (n+1)) z ∧ z ≠ j n := by
    refine ⟨j (n+2), ⟨⟨n+1,n+2,Or.inl rfl,rfl,rfl⟩, ?_⟩, ?_⟩
    · intro e
      have := j.injective e
      omega
    · rintro z ⟨⟨a,b,hr,ha,hb⟩,hne⟩
      have ha' := j.injective ha
      have hb' : b ≠ n := by
        intro e
        exact hne (hb.symm.trans (congrArg j e))
      unfold ray at hr
      exact hb.symm.trans (congrArg j (by omega))
  unfold step
  rw [dif_pos h]
  exact h.unique (Classical.choose_spec h).1
    ⟨⟨n+1,n+2,Or.inl rfl,rfl,rfl⟩,fun e => by have := j.injective e; omega⟩

private theorem recover {Y : Type} (j : Nat ≃ Y) :
    walk (step (forth j ray)) (j 0) (j 1) = j := by
  funext n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => rfl
    | 1 => rfl
    | n+2 =>
      rw [walk, ih n (by omega), ih (n+1) (by omega)]
      exact next_vertex j n

theorem OMA.solution : type_of% @OMA.S_mo_405567_c2.main := by
  constructor
  · intro Y j
    refine ⟨?_,recover j⟩
    have flip (x y : Y) : forth j ray x y → forth j ray y x := by
      rintro ⟨a,b,h,ha,hb⟩
      exact ⟨b,a,Or.symm h,hb,ha⟩
    exact fun x y => ⟨flip x y, flip y x⟩
  · intro P M j h
    have hj := M.recursion _ (M.uniqueSearch _ h) (j 0) (j 1)
    rw [recover j] at hj
    have bad := M.complement _ (M.diagonal _ hj)
    obtain ⟨n, hn⟩ := j.surjective ⟨_,bad⟩
    have e := congrArg Subtype.val hn
    have hiff : n ∈ (j n).val ↔ n ∉ (j n).val := by
      exact iff_of_eq (congrArg (fun S : Set Nat => n ∈ S) e)
    exact iff_not_self hiff
