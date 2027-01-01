import OMAStatements.S_mo_504469_c2
import Mathlib.Algebra.Group.Hom.Basic

theorem OMA.solution : type_of% @OMA.S_mo_504469_c2.main := by
  intro L U E Q G H _ _ A B c hr hp hd base kill
  constructor
  · intro bij n F x
    obtain ⟨a, rfl⟩ := (bij (n+1) F).2 x
    obtain ⟨u, hu⟩ := kill n F a
    exact ⟨u, by rw [← hr, hu, map_zero]⟩
  intro eff n
  induction n with
  | zero => exact base
  | succ n ih =>
    intro F
    constructor
    · have ker (x : G (n+1) F) (hx : c (n+1) F x = 0) : x = 0 := by
        obtain ⟨u, hu⟩ := kill n F x
        obtain ⟨y, hy⟩ := (A.exactF n F u x).mp hu
        have hz : B.delta n F u (c n (Q F u) y) = 0 := by rw [← hd, hy, hx]
        obtain ⟨z, hz⟩ := (B.exactQ n F u _).mp hz
        obtain ⟨w, hw⟩ := (ih (E F u)).2 z
        rw [← hy]
        apply (A.exactQ n F u y).mpr
        exact ⟨w, (ih (Q F u)).1 (by rw [hp, hw, hz])⟩
      intro x y h
      exact sub_eq_zero.mp (ker (x-y) (by rw [map_sub, h, sub_self]))
    · intro x
      obtain ⟨u, hu⟩ := eff n F x
      obtain ⟨y, hy⟩ := (B.exactF n F u x).mp hu
      obtain ⟨w, hw⟩ := (ih (Q F u)).2 y
      exact ⟨A.delta n F u w, by rw [hd, hw, hy]⟩
