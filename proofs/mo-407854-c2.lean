import OMAStatements.S_mo_407854_c2
import Mathlib.Init

open OMA.S_mo_407854_c2

private theorem moveOne {I : Type} (R : Word I → Word I → Prop) (a : Edge I)
    (w : Word I) : Paths (Squares R) (a :: w) (w ++ [a]) := by
  induction w with
  | nil => exact .refl _
  | cons b w ih =>
    have swap : Paths (Squares R) [a,b] [b,a] := .face (.inr ⟨a,b,rfl,rfl⟩)
    have step := (Paths.refl (R := Squares R) [b]).cat ih
    exact (swap.cat (.refl w)).trans step

theorem OMA.solution : type_of% @OMA.S_mo_407854_c2.main := by
  intro I R
  refine ⟨?_, ⟨?_, fun _ _ h => h.symm, fun _ _ _ h k => h.trans k,
    fun _ _ _ _ h k => h.cat k, ?_⟩, ?_⟩
  · intro u
    induction u with
    | nil => exact ⟨[], .refl _, .refl _⟩
    | cons a u ih =>
      obtain ⟨v, h, k⟩ := ih
      refine ⟨v ++ [turn a], ?_, ?_⟩
      · have cancel := (Paths.refl (R := R) [a]).cat (h.cat (.refl [turn a]))
        simpa using cancel.trans (.back a)
      · have reverse : Paths R [turn a, a] [] := by
          have eq : turn (turn a) = a := by simp [turn]
          simpa only [eq] using (Paths.back (R := R) (turn a))
        have cancel := (Paths.refl (R := R) v).cat (reverse.cat (.refl u))
        simpa using cancel.trans k
  · intro u v h
    induction h with
    | refl w => exact .refl w
    | symm _ ih => exact .symm ih
    | trans _ _ ih ik => exact .trans ih ik
    | cat _ _ ih ik => exact .cat ih ik
    | back a => exact .back a
    | face h => exact .face (.inl h)
  · intro u v
    induction u with
    | nil => simpa using (Paths.refl (R := Squares R) v)
    | cons a u ih =>
      have shift := (moveOne R a v).cat (.refl u)
      have step := (Paths.refl (R := Squares R) [a]).cat ih
      exact step.trans (by simpa using shift)
  · intro E H u v h
    obtain ⟨inc, symm, trans, cat, comm⟩ := H
    induction h with
    | refl w => exact inc _ _ (.refl w)
    | symm _ ih => exact symm _ _ ih
    | trans _ _ ih ik => exact trans _ _ _ ih ik
    | cat _ _ ih ik => exact cat _ _ _ _ ih ik
    | back a => exact inc _ _ (.back a)
    | face h =>
      rcases h with h | ⟨a,b,rfl,rfl⟩
      · exact inc _ _ (.face h)
      · exact comm [a] [b]
